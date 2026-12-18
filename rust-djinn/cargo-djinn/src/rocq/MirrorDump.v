(** MirrorDump.v — run by `cargo djinn` to read the shapes of Rocq inductive
    types for the mirror (`mirror_rocq.rs`). Not part of the proof project.

    For each root (a type: an inductive, or one applied to arguments) it
    prints DJINN-ROOT <the type>; then, for every inductive the roots and
    their constructors' arguments mention (except those in the stop list):
      DJINN-IND <path> <number of parameters>
      DJINN-CTOR <constructor path>
      DJINN-ARG <binder name or _> <type>
    where a type is an s-expression over fully qualified names:
      (I path args..)  an inductive      (C path args..)  a constant
      (R n)            a bound variable  (S)              a sort      (?) other
    Defined types are unfolded, except the stop list's. *)
@@REQUIRES@@
From Ltac2 Require Import Ltac2.
Import Ltac2.Constr.Unsafe.

Ltac2 path_of (r : Std.reference) : string :=
  String.concat "." (List.map Ident.to_string (Env.path r)).
Ltac2 int_str (n : int) : string := Message.to_string (Message.of_int n).

Ltac2 rec sexp (t : constr) : string :=
  match kind t with
  | Ind i _ => String.concat "" ["(I "; path_of (Std.IndRef i); ")"]
  | Constant c _ => String.concat "" ["(C "; path_of (Std.ConstRef c); ")"]
  | Rel n => String.concat "" ["(R "; int_str n; ")"]
  | Sort _ => "(S)"
  | App f args =>
      let head := sexp f in
      let inner := String.sub head 1 (Int.sub (String.length head) 2) in
      String.concat "" ["("; inner; " "; String.concat " " (List.map sexp (Array.to_list args)); ")"]
  | _ => "(?)"
  end.

(* [t] with its defined types unfolded ([ident] is [positive]), except the
   stop list's (the leaves); an opaque one stays *)
Ltac2 rec norm (stop : string list) (t : constr) : constr :=
  let head := match kind t with App f _ => f | _ => t end in
  match kind head with
  | Constant c _ =>
      if List.mem String.equal (path_of (Std.ConstRef c)) stop then t else
      let t' := Control.plus (fun () => Std.eval_red t) (fun _ => t) in
      if Constr.equal t' t then t else norm stop t'
  | _ =>
      match kind t with
      | App f args => make (App f (Array.map (norm stop) args))
      | _ => t
      end
  end.

(* the inductives a type mentions *)
Ltac2 rec inds_of (t : constr) : inductive list :=
  match kind t with
  | Ind i _ => [i]
  | App f args => List.concat (List.map inds_of (f :: Array.to_list args))
  | _ => []
  end.

Ltac2 say (l : string list) : unit := Message.print (Message.of_string (String.concat " " l)).

(* print [i], then the inductives its constructors mention; returns the
   paths printed so far *)
Ltac2 rec dump_ind (stop : string list) (seen : string list) (i : inductive) : string list :=
  let p := path_of (Std.IndRef i) in
  if Bool.or (List.mem String.equal p seen) (List.mem String.equal p stop) then seen else (
  let d := Ind.data i in
  let np := Ind.nparams d in
  say ["DJINN-IND"; p; int_str np];
  let rec ctors k :=
    if Int.equal k (Ind.nconstructors d) then [] else Ind.get_constructor d k :: ctors (Int.add k 1) in
  let todo := List.concat (List.map (fun c =>
    let ty := Constr.type (Env.instantiate (Std.ConstructRef c)) in
    say ["DJINN-CTOR"; path_of (Std.ConstructRef c)];
    let rec args t k :=
      match kind t with
      | Prod b body =>
          if Int.le np k then (
            let n := match Constr.Binder.name b with Some x => Ident.to_string x | None => "_" end in
            let bt := norm stop (Constr.Binder.type b) in
            say ["DJINN-ARG"; n; sexp bt];
            List.append (inds_of bt) (args body (Int.add k 1)))
          else args body (Int.add k 1)
      | _ => []
      end in
    args ty 0) (ctors 0)) in
  List.fold_left (dump_ind stop) (p :: seen) todo).

Ltac2 dump (stop : string list) (roots : constr list) :=
  let _ := List.fold_left (fun seen r =>
    let t := norm stop r in
    say ["DJINN-ROOT"; sexp t];
    List.fold_left (dump_ind stop) seen (inds_of t)) [] roots in
  say ["DJINN-END"].

Ltac2 Eval dump @@STOPS@@ @@ROOTS@@.
