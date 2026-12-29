-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Trusted.MirAst

@[expose] public section

namespace Captured

def body_0 : Trusted.MirAst.Body :=
  {
    argumentCount := 3,
    isUnsafe := false,
    locals := [
      (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 true),
      (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 true),
      (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 true),
      (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 true),
      Trusted.MirAst.MirTy.bool,
      (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 true),
      (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 true),
      Trusted.MirAst.MirTy.bool,
      (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 true),
      (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 true)
    ],
    basicBlocks := [
      ({
        statements := [
          (Trusted.MirAst.StatementKind.storageLive 4),
          (Trusted.MirAst.StatementKind.storageLive 5),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 5 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 1 [])))),
          (Trusted.MirAst.StatementKind.storageLive 6),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 6 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 2 [])))),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 4 []) (Trusted.MirAst.Rvalue.binaryOp Trusted.MirAst.BinOp.lt (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 5 [])) (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 6 []))))
        ],
        terminator := (Trusted.MirAst.TerminatorKind.switchInt
          (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 4 []))
          (Trusted.MirAst.SwitchTargets.mk
            [
              ((BitVec.ofNat 128 0), 2)
            ]
            1)),
        cleanup := false
      } : Trusted.MirAst.BasicBlock),
      ({
        statements := [
          (Trusted.MirAst.StatementKind.storageDead 6),
          (Trusted.MirAst.StatementKind.storageDead 5),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 0 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 2 []))))
        ],
        terminator := (Trusted.MirAst.TerminatorKind.goto 6),
        cleanup := false
      } : Trusted.MirAst.BasicBlock),
      ({
        statements := [
          (Trusted.MirAst.StatementKind.storageDead 6),
          (Trusted.MirAst.StatementKind.storageDead 5),
          (Trusted.MirAst.StatementKind.storageLive 7),
          (Trusted.MirAst.StatementKind.storageLive 8),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 8 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 1 [])))),
          (Trusted.MirAst.StatementKind.storageLive 9),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 9 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 3 [])))),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 7 []) (Trusted.MirAst.Rvalue.binaryOp Trusted.MirAst.BinOp.gt (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 8 [])) (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 9 []))))
        ],
        terminator := (Trusted.MirAst.TerminatorKind.switchInt
          (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 7 []))
          (Trusted.MirAst.SwitchTargets.mk
            [
              ((BitVec.ofNat 128 0), 4)
            ]
            3)),
        cleanup := false
      } : Trusted.MirAst.BasicBlock),
      ({
        statements := [
          (Trusted.MirAst.StatementKind.storageDead 9),
          (Trusted.MirAst.StatementKind.storageDead 8),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 0 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 3 []))))
        ],
        terminator := (Trusted.MirAst.TerminatorKind.goto 5),
        cleanup := false
      } : Trusted.MirAst.BasicBlock),
      ({
        statements := [
          (Trusted.MirAst.StatementKind.storageDead 9),
          (Trusted.MirAst.StatementKind.storageDead 8),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 0 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 1 []))))
        ],
        terminator := (Trusted.MirAst.TerminatorKind.goto 5),
        cleanup := false
      } : Trusted.MirAst.BasicBlock),
      ({
        statements := [
          (Trusted.MirAst.StatementKind.storageDead 7)
        ],
        terminator := (Trusted.MirAst.TerminatorKind.goto 6),
        cleanup := false
      } : Trusted.MirAst.BasicBlock),
      ({
        statements := [
          (Trusted.MirAst.StatementKind.storageDead 4)
        ],
        terminator := Trusted.MirAst.TerminatorKind.return_,
        cleanup := false
      } : Trusted.MirAst.BasicBlock)
    ],
    identity := (Trusted.MirAst.stringAppend (_root_.String.ofList [(_root_.Char.ofNat 114), (_root_.Char.ofNat 117), (_root_.Char.ofNat 115), (_root_.Char.ofNat 116), (_root_.Char.ofNat 45), (_root_.Char.ofNat 112), (_root_.Char.ofNat 97), (_root_.Char.ofNat 116), (_root_.Char.ofNat 104), (_root_.Char.ofNat 45), (_root_.Char.ofNat 118), (_root_.Char.ofNat 49), (_root_.Char.ofNat 58), (_root_.Char.ofNat 58), (_root_.Char.ofNat 115), (_root_.Char.ofNat 111)])
      (_root_.String.ofList [(_root_.Char.ofNat 108), (_root_.Char.ofNat 117), (_root_.Char.ofNat 116), (_root_.Char.ofNat 105), (_root_.Char.ofNat 111), (_root_.Char.ofNat 110), (_root_.Char.ofNat 58), (_root_.Char.ofNat 58), (_root_.Char.ofNat 99), (_root_.Char.ofNat 108), (_root_.Char.ofNat 97), (_root_.Char.ofNat 109), (_root_.Char.ofNat 112)])),
    isExternal := false,
    abi := Trusted.MirAst.AbiKind.rust
  }

def body_1 : Trusted.MirAst.Body :=
  {
    argumentCount := 1,
    isUnsafe := false,
    locals := (_root_.List.append [
        (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false),
        (Trusted.MirAst.MirTy.ref Trusted.MirAst.Mutability.shared (Trusted.MirAst.MirTy.slice (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 true))),
        (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false),
        (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false),
        Trusted.MirAst.MirTy.unit,
        Trusted.MirAst.MirTy.unit,
        Trusted.MirAst.MirTy.bool,
        (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false),
        (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false),
        (Trusted.MirAst.MirTy.ref Trusted.MirAst.Mutability.shared (Trusted.MirAst.MirTy.slice (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 true))),
        Trusted.MirAst.MirTy.unit,
        Trusted.MirAst.MirTy.bool,
        (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 true),
        (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false),
        (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false),
        Trusted.MirAst.MirTy.bool
      ]
      [
        (Trusted.MirAst.MirTy.tuple [(Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false), Trusted.MirAst.MirTy.bool]),
        (Trusted.MirAst.MirTy.tuple [(Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false), Trusted.MirAst.MirTy.bool]),
        Trusted.MirAst.MirTy.never,
        Trusted.MirAst.MirTy.unit,
        Trusted.MirAst.MirTy.never
      ]),
    basicBlocks := [
      ({
        statements := [
          (Trusted.MirAst.StatementKind.storageLive 2),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 2 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.constant (Trusted.MirAst.ConstOperand.mk (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false) (Trusted.MirAst.ConstLit.scalar (BitVec.ofNat 128 0)))))),
          (Trusted.MirAst.StatementKind.storageLive 3),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 3 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.constant (Trusted.MirAst.ConstOperand.mk (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false) (Trusted.MirAst.ConstLit.scalar (BitVec.ofNat 128 0)))))),
          (Trusted.MirAst.StatementKind.storageLive 4)
        ],
        terminator := (Trusted.MirAst.TerminatorKind.goto 1),
        cleanup := false
      } : Trusted.MirAst.BasicBlock),
      ({
        statements := [
          (Trusted.MirAst.StatementKind.storageLive 6),
          (Trusted.MirAst.StatementKind.storageLive 7),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 7 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 3 [])))),
          (Trusted.MirAst.StatementKind.storageLive 8),
          (Trusted.MirAst.StatementKind.storageLive 9),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 9 []) (Trusted.MirAst.Rvalue.ref Trusted.MirAst.Mutability.shared (Trusted.MirAst.Place.mk 1 [Trusted.MirAst.ProjectionElem.deref])))
        ],
        terminator := (Trusted.MirAst.TerminatorKind.coreCall Trusted.MirAst.CoreCallOp.sliceLen [
            (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 9 []))
          ] (Trusted.MirAst.Place.mk 8 []) (some 2) Trusted.MirAst.UnwindAction.unreachable),
        cleanup := false
      } : Trusted.MirAst.BasicBlock),
      ({
        statements := [
          (Trusted.MirAst.StatementKind.storageDead 9),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 6 []) (Trusted.MirAst.Rvalue.binaryOp Trusted.MirAst.BinOp.lt (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 7 [])) (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 8 []))))
        ],
        terminator := (Trusted.MirAst.TerminatorKind.switchInt
          (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 6 []))
          (Trusted.MirAst.SwitchTargets.mk
            [
              ((BitVec.ofNat 128 0), 10)
            ]
            3)),
        cleanup := false
      } : Trusted.MirAst.BasicBlock),
      ({
        statements := [
          (Trusted.MirAst.StatementKind.storageDead 8),
          (Trusted.MirAst.StatementKind.storageDead 7),
          (Trusted.MirAst.StatementKind.storageLive 10),
          (Trusted.MirAst.StatementKind.storageLive 11),
          (Trusted.MirAst.StatementKind.storageLive 12),
          (Trusted.MirAst.StatementKind.storageLive 13),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 13 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 3 [])))),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 14 []) (Trusted.MirAst.Rvalue.unaryOp Trusted.MirAst.UnOp.ptrMetadata (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 1 [])))),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 15 []) (Trusted.MirAst.Rvalue.binaryOp Trusted.MirAst.BinOp.lt (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 13 [])) (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 14 []))))
        ],
        terminator := (Trusted.MirAst.TerminatorKind.assert (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 15 [])) true Trusted.MirAst.AssertKind.boundsCheck 4 Trusted.MirAst.UnwindAction.unreachable),
        cleanup := false
      } : Trusted.MirAst.BasicBlock),
      ({
        statements := [
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 12 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 1 [Trusted.MirAst.ProjectionElem.deref, (Trusted.MirAst.ProjectionElem.index 13)])))),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 11 []) (Trusted.MirAst.Rvalue.binaryOp Trusted.MirAst.BinOp.lt (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 12 [])) (Trusted.MirAst.Operand.constant (Trusted.MirAst.ConstOperand.mk (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 true) (Trusted.MirAst.ConstLit.scalar (BitVec.ofNat 128 0))))))
        ],
        terminator := (Trusted.MirAst.TerminatorKind.switchInt
          (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 11 []))
          (Trusted.MirAst.SwitchTargets.mk
            [
              ((BitVec.ofNat 128 0), 7)
            ]
            5)),
        cleanup := false
      } : Trusted.MirAst.BasicBlock),
      ({
        statements := [
          (Trusted.MirAst.StatementKind.storageDead 13),
          (Trusted.MirAst.StatementKind.storageDead 12),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 16 []) (Trusted.MirAst.Rvalue.binaryOp Trusted.MirAst.BinOp.addWithOverflow (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 2 [])) (Trusted.MirAst.Operand.constant (Trusted.MirAst.ConstOperand.mk (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false) (Trusted.MirAst.ConstLit.scalar (BitVec.ofNat 128 1))))))
        ],
        terminator := (Trusted.MirAst.TerminatorKind.assert (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 16 [(Trusted.MirAst.ProjectionElem.field 1 Trusted.MirAst.MirTy.bool)])) false (Trusted.MirAst.AssertKind.overflow Trusted.MirAst.BinOp.add) 6 Trusted.MirAst.UnwindAction.unreachable),
        cleanup := false
      } : Trusted.MirAst.BasicBlock),
      ({
        statements := [
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 2 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 16 [(Trusted.MirAst.ProjectionElem.field 0 (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false))])))),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 10 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.constant (Trusted.MirAst.ConstOperand.mk Trusted.MirAst.MirTy.unit Trusted.MirAst.ConstLit.zeroSized))))
        ],
        terminator := (Trusted.MirAst.TerminatorKind.goto 8),
        cleanup := false
      } : Trusted.MirAst.BasicBlock),
      ({
        statements := [
          (Trusted.MirAst.StatementKind.storageDead 13),
          (Trusted.MirAst.StatementKind.storageDead 12),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 10 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.constant (Trusted.MirAst.ConstOperand.mk Trusted.MirAst.MirTy.unit Trusted.MirAst.ConstLit.zeroSized))))
        ],
        terminator := (Trusted.MirAst.TerminatorKind.goto 8),
        cleanup := false
      } : Trusted.MirAst.BasicBlock),
      ({
        statements := [
          (Trusted.MirAst.StatementKind.storageDead 11),
          (Trusted.MirAst.StatementKind.storageDead 10),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 17 []) (Trusted.MirAst.Rvalue.binaryOp Trusted.MirAst.BinOp.addWithOverflow (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 3 [])) (Trusted.MirAst.Operand.constant (Trusted.MirAst.ConstOperand.mk (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false) (Trusted.MirAst.ConstLit.scalar (BitVec.ofNat 128 1))))))
        ],
        terminator := (Trusted.MirAst.TerminatorKind.assert (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 17 [(Trusted.MirAst.ProjectionElem.field 1 Trusted.MirAst.MirTy.bool)])) false (Trusted.MirAst.AssertKind.overflow Trusted.MirAst.BinOp.add) 9 Trusted.MirAst.UnwindAction.unreachable),
        cleanup := false
      } : Trusted.MirAst.BasicBlock),
      ({
        statements := [
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 3 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 17 [(Trusted.MirAst.ProjectionElem.field 0 (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false))])))),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 5 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.constant (Trusted.MirAst.ConstOperand.mk Trusted.MirAst.MirTy.unit Trusted.MirAst.ConstLit.zeroSized)))),
          (Trusted.MirAst.StatementKind.storageDead 6)
        ],
        terminator := (Trusted.MirAst.TerminatorKind.goto 1),
        cleanup := false
      } : Trusted.MirAst.BasicBlock),
      ({
        statements := [
          (Trusted.MirAst.StatementKind.storageDead 8),
          (Trusted.MirAst.StatementKind.storageDead 7),
          (Trusted.MirAst.StatementKind.storageLive 19),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 4 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.constant (Trusted.MirAst.ConstOperand.mk Trusted.MirAst.MirTy.unit Trusted.MirAst.ConstLit.zeroSized)))),
          (Trusted.MirAst.StatementKind.storageDead 19),
          (Trusted.MirAst.StatementKind.storageDead 6),
          (Trusted.MirAst.StatementKind.storageDead 4),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 0 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 2 [])))),
          (Trusted.MirAst.StatementKind.storageDead 3),
          (Trusted.MirAst.StatementKind.storageDead 2)
        ],
        terminator := Trusted.MirAst.TerminatorKind.return_,
        cleanup := false
      } : Trusted.MirAst.BasicBlock)
    ],
    identity := (Trusted.MirAst.stringAppend (_root_.String.ofList [(_root_.Char.ofNat 114), (_root_.Char.ofNat 117), (_root_.Char.ofNat 115), (_root_.Char.ofNat 116), (_root_.Char.ofNat 45), (_root_.Char.ofNat 112), (_root_.Char.ofNat 97), (_root_.Char.ofNat 116), (_root_.Char.ofNat 104), (_root_.Char.ofNat 45), (_root_.Char.ofNat 118), (_root_.Char.ofNat 49), (_root_.Char.ofNat 58), (_root_.Char.ofNat 58), (_root_.Char.ofNat 115), (_root_.Char.ofNat 111)])
      (Trusted.MirAst.stringAppend (_root_.String.ofList [(_root_.Char.ofNat 108), (_root_.Char.ofNat 117), (_root_.Char.ofNat 116), (_root_.Char.ofNat 105), (_root_.Char.ofNat 111), (_root_.Char.ofNat 110), (_root_.Char.ofNat 58), (_root_.Char.ofNat 58), (_root_.Char.ofNat 99), (_root_.Char.ofNat 111), (_root_.Char.ofNat 117), (_root_.Char.ofNat 110), (_root_.Char.ofNat 116), (_root_.Char.ofNat 95), (_root_.Char.ofNat 110), (_root_.Char.ofNat 101)])
        (_root_.String.ofList [(_root_.Char.ofNat 103), (_root_.Char.ofNat 97), (_root_.Char.ofNat 116), (_root_.Char.ofNat 105), (_root_.Char.ofNat 118), (_root_.Char.ofNat 101)]))),
    isExternal := false,
    abi := Trusted.MirAst.AbiKind.rust
  }

def body_2 : Trusted.MirAst.Body :=
  {
    argumentCount := 2,
    isUnsafe := false,
    locals := [
      (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 true),
      (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 true),
      (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 true),
      Trusted.MirAst.MirTy.bool,
      (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 true),
      (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 true)
    ],
    basicBlocks := [
      ({
        statements := [
          (Trusted.MirAst.StatementKind.storageLive 3),
          (Trusted.MirAst.StatementKind.storageLive 4),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 4 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 1 [])))),
          (Trusted.MirAst.StatementKind.storageLive 5),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 5 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 2 [])))),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 3 []) (Trusted.MirAst.Rvalue.binaryOp Trusted.MirAst.BinOp.le (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 4 [])) (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 5 []))))
        ],
        terminator := (Trusted.MirAst.TerminatorKind.switchInt
          (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 3 []))
          (Trusted.MirAst.SwitchTargets.mk
            [
              ((BitVec.ofNat 128 0), 2)
            ]
            1)),
        cleanup := false
      } : Trusted.MirAst.BasicBlock),
      ({
        statements := [
          (Trusted.MirAst.StatementKind.storageDead 5),
          (Trusted.MirAst.StatementKind.storageDead 4),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 0 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 1 []))))
        ],
        terminator := (Trusted.MirAst.TerminatorKind.goto 3),
        cleanup := false
      } : Trusted.MirAst.BasicBlock),
      ({
        statements := [
          (Trusted.MirAst.StatementKind.storageDead 5),
          (Trusted.MirAst.StatementKind.storageDead 4),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 0 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 2 []))))
        ],
        terminator := (Trusted.MirAst.TerminatorKind.goto 3),
        cleanup := false
      } : Trusted.MirAst.BasicBlock),
      ({
        statements := [
          (Trusted.MirAst.StatementKind.storageDead 3)
        ],
        terminator := Trusted.MirAst.TerminatorKind.return_,
        cleanup := false
      } : Trusted.MirAst.BasicBlock)
    ],
    identity := (Trusted.MirAst.stringAppend (_root_.String.ofList [(_root_.Char.ofNat 114), (_root_.Char.ofNat 117), (_root_.Char.ofNat 115), (_root_.Char.ofNat 116), (_root_.Char.ofNat 45), (_root_.Char.ofNat 112), (_root_.Char.ofNat 97), (_root_.Char.ofNat 116), (_root_.Char.ofNat 104), (_root_.Char.ofNat 45), (_root_.Char.ofNat 118), (_root_.Char.ofNat 49), (_root_.Char.ofNat 58), (_root_.Char.ofNat 58), (_root_.Char.ofNat 115), (_root_.Char.ofNat 111)])
      (_root_.String.ofList [(_root_.Char.ofNat 108), (_root_.Char.ofNat 117), (_root_.Char.ofNat 116), (_root_.Char.ofNat 105), (_root_.Char.ofNat 111), (_root_.Char.ofNat 110), (_root_.Char.ofNat 58), (_root_.Char.ofNat 58), (_root_.Char.ofNat 109), (_root_.Char.ofNat 105), (_root_.Char.ofNat 110)])),
    isExternal := false,
    abi := Trusted.MirAst.AbiKind.rust
  }

def body_3 : Trusted.MirAst.Body :=
  {
    argumentCount := 2,
    isUnsafe := false,
    locals := [
      (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 true),
      (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 true),
      (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 true),
      Trusted.MirAst.MirTy.bool,
      (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 true),
      (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 true)
    ],
    basicBlocks := [
      ({
        statements := [
          (Trusted.MirAst.StatementKind.storageLive 3),
          (Trusted.MirAst.StatementKind.storageLive 4),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 4 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 1 [])))),
          (Trusted.MirAst.StatementKind.storageLive 5),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 5 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 2 [])))),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 3 []) (Trusted.MirAst.Rvalue.binaryOp Trusted.MirAst.BinOp.ge (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 4 [])) (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 5 []))))
        ],
        terminator := (Trusted.MirAst.TerminatorKind.switchInt
          (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 3 []))
          (Trusted.MirAst.SwitchTargets.mk
            [
              ((BitVec.ofNat 128 0), 2)
            ]
            1)),
        cleanup := false
      } : Trusted.MirAst.BasicBlock),
      ({
        statements := [
          (Trusted.MirAst.StatementKind.storageDead 5),
          (Trusted.MirAst.StatementKind.storageDead 4),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 0 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 1 []))))
        ],
        terminator := (Trusted.MirAst.TerminatorKind.goto 3),
        cleanup := false
      } : Trusted.MirAst.BasicBlock),
      ({
        statements := [
          (Trusted.MirAst.StatementKind.storageDead 5),
          (Trusted.MirAst.StatementKind.storageDead 4),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 0 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 2 []))))
        ],
        terminator := (Trusted.MirAst.TerminatorKind.goto 3),
        cleanup := false
      } : Trusted.MirAst.BasicBlock),
      ({
        statements := [
          (Trusted.MirAst.StatementKind.storageDead 3)
        ],
        terminator := Trusted.MirAst.TerminatorKind.return_,
        cleanup := false
      } : Trusted.MirAst.BasicBlock)
    ],
    identity := (Trusted.MirAst.stringAppend (_root_.String.ofList [(_root_.Char.ofNat 114), (_root_.Char.ofNat 117), (_root_.Char.ofNat 115), (_root_.Char.ofNat 116), (_root_.Char.ofNat 45), (_root_.Char.ofNat 112), (_root_.Char.ofNat 97), (_root_.Char.ofNat 116), (_root_.Char.ofNat 104), (_root_.Char.ofNat 45), (_root_.Char.ofNat 118), (_root_.Char.ofNat 49), (_root_.Char.ofNat 58), (_root_.Char.ofNat 58), (_root_.Char.ofNat 115), (_root_.Char.ofNat 111)])
      (_root_.String.ofList [(_root_.Char.ofNat 108), (_root_.Char.ofNat 117), (_root_.Char.ofNat 116), (_root_.Char.ofNat 105), (_root_.Char.ofNat 111), (_root_.Char.ofNat 110), (_root_.Char.ofNat 58), (_root_.Char.ofNat 58), (_root_.Char.ofNat 109), (_root_.Char.ofNat 97), (_root_.Char.ofNat 120)])),
    isExternal := false,
    abi := Trusted.MirAst.AbiKind.rust
  }

def program : Trusted.MirAst.Program :=
  {
    pointerWidthBits := 64,
    mirProfileVersion := 2,
    scope := Trusted.MirAst.VerificationScope.unit,
    entryDefId := 0,
    bodies := [
      body_0,
      body_1,
      body_2,
      body_3
    ],
    overflowChecks := true,
    panicStrategy := Trusted.MirAst.PanicStrategy.abort,
    hasLocalPanicHandler := false
  }

end Captured

end
