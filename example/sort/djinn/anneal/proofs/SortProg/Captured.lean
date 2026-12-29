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

def body_0_blocks_c0 : _root_.List Trusted.MirAst.BasicBlock :=
  [
    ({
      statements := [
        (Trusted.MirAst.StatementKind.storageLive 2),
        (Trusted.MirAst.StatementKind.storageLive 3),
        (Trusted.MirAst.StatementKind.storageLive 4),
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 4 []) (Trusted.MirAst.Rvalue.ref Trusted.MirAst.Mutability.mut (Trusted.MirAst.Place.mk 1 [Trusted.MirAst.ProjectionElem.deref])))
      ],
      terminator := (Trusted.MirAst.TerminatorKind.coreCall Trusted.MirAst.CoreCallOp.vecDerefMut [
          (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 4 []))
        ] (Trusted.MirAst.Place.mk 3 []) (some 1) Trusted.MirAst.UnwindAction.unreachable),
      cleanup := false
    } : Trusted.MirAst.BasicBlock),
    ({
      statements := [
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 2 []) (Trusted.MirAst.Rvalue.ref Trusted.MirAst.Mutability.mut (Trusted.MirAst.Place.mk 3 [Trusted.MirAst.ProjectionElem.deref]))),
        (Trusted.MirAst.StatementKind.storageDead 4),
        (Trusted.MirAst.StatementKind.storageDead 3),
        (Trusted.MirAst.StatementKind.storageLive 5),
        (Trusted.MirAst.StatementKind.storageLive 6),
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 6 []) (Trusted.MirAst.Rvalue.ref Trusted.MirAst.Mutability.shared (Trusted.MirAst.Place.mk 2 [Trusted.MirAst.ProjectionElem.deref])))
      ],
      terminator := (Trusted.MirAst.TerminatorKind.coreCall Trusted.MirAst.CoreCallOp.sliceLen [
          (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 6 []))
        ] (Trusted.MirAst.Place.mk 5 []) (some 2) Trusted.MirAst.UnwindAction.unreachable),
      cleanup := false
    } : Trusted.MirAst.BasicBlock),
    ({
      statements := [
        (Trusted.MirAst.StatementKind.storageDead 6),
        (Trusted.MirAst.StatementKind.storageLive 7),
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 7 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.constant (Trusted.MirAst.ConstOperand.mk (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false) (Trusted.MirAst.ConstLit.scalar (BitVec.ofNat 128 0))))))
      ],
      terminator := (Trusted.MirAst.TerminatorKind.goto 3),
      cleanup := false
    } : Trusted.MirAst.BasicBlock),
    ({
      statements := [
        (Trusted.MirAst.StatementKind.storageLive 9),
        (Trusted.MirAst.StatementKind.storageLive 10),
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 10 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 7 [])))),
        (Trusted.MirAst.StatementKind.storageLive 11),
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 11 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 5 [])))),
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 9 []) (Trusted.MirAst.Rvalue.binaryOp Trusted.MirAst.BinOp.lt (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 10 [])) (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 11 []))))
      ],
      terminator := (Trusted.MirAst.TerminatorKind.switchInt
        (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 9 []))
        (Trusted.MirAst.SwitchTargets.mk
          [
            ((BitVec.ofNat 128 0), 20)
          ]
          4)),
      cleanup := false
    } : Trusted.MirAst.BasicBlock),
    ({
      statements := [
        (Trusted.MirAst.StatementKind.storageDead 11),
        (Trusted.MirAst.StatementKind.storageDead 10),
        (Trusted.MirAst.StatementKind.storageLive 12),
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 12 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 7 [])))),
        (Trusted.MirAst.StatementKind.storageLive 13),
        (Trusted.MirAst.StatementKind.storageLive 14),
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 14 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 7 [])))),
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 15 []) (Trusted.MirAst.Rvalue.binaryOp Trusted.MirAst.BinOp.addWithOverflow (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 14 [])) (Trusted.MirAst.Operand.constant (Trusted.MirAst.ConstOperand.mk (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false) (Trusted.MirAst.ConstLit.scalar (BitVec.ofNat 128 1))))))
      ],
      terminator := (Trusted.MirAst.TerminatorKind.assert (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 15 [(Trusted.MirAst.ProjectionElem.field 1 Trusted.MirAst.MirTy.bool)])) false (Trusted.MirAst.AssertKind.overflow Trusted.MirAst.BinOp.add) 5 Trusted.MirAst.UnwindAction.unreachable),
      cleanup := false
    } : Trusted.MirAst.BasicBlock),
    ({
      statements := [
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 13 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 15 [(Trusted.MirAst.ProjectionElem.field 0 (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false))])))),
        (Trusted.MirAst.StatementKind.storageDead 14),
        (Trusted.MirAst.StatementKind.storageLive 16)
      ],
      terminator := (Trusted.MirAst.TerminatorKind.goto 6),
      cleanup := false
    } : Trusted.MirAst.BasicBlock),
    ({
      statements := [
        (Trusted.MirAst.StatementKind.storageLive 17),
        (Trusted.MirAst.StatementKind.storageLive 18),
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 18 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 13 [])))),
        (Trusted.MirAst.StatementKind.storageLive 19),
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 19 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 5 [])))),
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 17 []) (Trusted.MirAst.Rvalue.binaryOp Trusted.MirAst.BinOp.lt (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 18 [])) (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 19 []))))
      ],
      terminator := (Trusted.MirAst.TerminatorKind.switchInt
        (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 17 []))
        (Trusted.MirAst.SwitchTargets.mk
          [
            ((BitVec.ofNat 128 0), 14)
          ]
          7)),
      cleanup := false
    } : Trusted.MirAst.BasicBlock),
    ({
      statements := [
        (Trusted.MirAst.StatementKind.storageDead 19),
        (Trusted.MirAst.StatementKind.storageDead 18),
        (Trusted.MirAst.StatementKind.storageLive 20),
        (Trusted.MirAst.StatementKind.storageLive 21),
        (Trusted.MirAst.StatementKind.storageLive 22),
        (Trusted.MirAst.StatementKind.storageLive 23),
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 23 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 13 [])))),
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 24 []) (Trusted.MirAst.Rvalue.fakeAddressOf (Trusted.MirAst.Place.mk 2 [Trusted.MirAst.ProjectionElem.deref]))),
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 25 []) (Trusted.MirAst.Rvalue.unaryOp Trusted.MirAst.UnOp.ptrMetadata (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 24 [])))),
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 26 []) (Trusted.MirAst.Rvalue.binaryOp Trusted.MirAst.BinOp.lt (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 23 [])) (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 25 []))))
      ],
      terminator := (Trusted.MirAst.TerminatorKind.assert (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 26 [])) true Trusted.MirAst.AssertKind.boundsCheck 8 Trusted.MirAst.UnwindAction.unreachable),
      cleanup := false
    } : Trusted.MirAst.BasicBlock),
    ({
      statements := [
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 22 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 2 [Trusted.MirAst.ProjectionElem.deref, (Trusted.MirAst.ProjectionElem.index 23)])))),
        (Trusted.MirAst.StatementKind.storageLive 27),
        (Trusted.MirAst.StatementKind.storageLive 28),
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 28 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 12 [])))),
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 29 []) (Trusted.MirAst.Rvalue.fakeAddressOf (Trusted.MirAst.Place.mk 2 [Trusted.MirAst.ProjectionElem.deref]))),
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 30 []) (Trusted.MirAst.Rvalue.unaryOp Trusted.MirAst.UnOp.ptrMetadata (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 29 [])))),
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 31 []) (Trusted.MirAst.Rvalue.binaryOp Trusted.MirAst.BinOp.lt (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 28 [])) (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 30 []))))
      ],
      terminator := (Trusted.MirAst.TerminatorKind.assert (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 31 [])) true Trusted.MirAst.AssertKind.boundsCheck 9 Trusted.MirAst.UnwindAction.unreachable),
      cleanup := false
    } : Trusted.MirAst.BasicBlock),
    ({
      statements := [
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 27 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 2 [Trusted.MirAst.ProjectionElem.deref, (Trusted.MirAst.ProjectionElem.index 28)])))),
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 21 []) (Trusted.MirAst.Rvalue.binaryOp Trusted.MirAst.BinOp.lt (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 22 [])) (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 27 []))))
      ],
      terminator := (Trusted.MirAst.TerminatorKind.switchInt
        (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 21 []))
        (Trusted.MirAst.SwitchTargets.mk
          [
            ((BitVec.ofNat 128 0), 11)
          ]
          10)),
      cleanup := false
    } : Trusted.MirAst.BasicBlock),
    ({
      statements := [
        (Trusted.MirAst.StatementKind.storageDead 28),
        (Trusted.MirAst.StatementKind.storageDead 27),
        (Trusted.MirAst.StatementKind.storageDead 23),
        (Trusted.MirAst.StatementKind.storageDead 22),
        (Trusted.MirAst.StatementKind.storageLive 32),
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 32 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 13 [])))),
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 12 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 32 [])))),
        (Trusted.MirAst.StatementKind.storageDead 32),
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 20 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.constant (Trusted.MirAst.ConstOperand.mk Trusted.MirAst.MirTy.unit Trusted.MirAst.ConstLit.zeroSized))))
      ],
      terminator := (Trusted.MirAst.TerminatorKind.goto 12),
      cleanup := false
    } : Trusted.MirAst.BasicBlock),
    ({
      statements := [
        (Trusted.MirAst.StatementKind.storageDead 28),
        (Trusted.MirAst.StatementKind.storageDead 27),
        (Trusted.MirAst.StatementKind.storageDead 23),
        (Trusted.MirAst.StatementKind.storageDead 22),
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 20 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.constant (Trusted.MirAst.ConstOperand.mk Trusted.MirAst.MirTy.unit Trusted.MirAst.ConstLit.zeroSized))))
      ],
      terminator := (Trusted.MirAst.TerminatorKind.goto 12),
      cleanup := false
    } : Trusted.MirAst.BasicBlock),
    ({
      statements := [
        (Trusted.MirAst.StatementKind.storageDead 21),
        (Trusted.MirAst.StatementKind.storageDead 20),
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 33 []) (Trusted.MirAst.Rvalue.binaryOp Trusted.MirAst.BinOp.addWithOverflow (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 13 [])) (Trusted.MirAst.Operand.constant (Trusted.MirAst.ConstOperand.mk (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false) (Trusted.MirAst.ConstLit.scalar (BitVec.ofNat 128 1))))))
      ],
      terminator := (Trusted.MirAst.TerminatorKind.assert (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 33 [(Trusted.MirAst.ProjectionElem.field 1 Trusted.MirAst.MirTy.bool)])) false (Trusted.MirAst.AssertKind.overflow Trusted.MirAst.BinOp.add) 13 Trusted.MirAst.UnwindAction.unreachable),
      cleanup := false
    } : Trusted.MirAst.BasicBlock),
    ({
      statements := [
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 13 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 33 [(Trusted.MirAst.ProjectionElem.field 0 (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false))])))),
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 8 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.constant (Trusted.MirAst.ConstOperand.mk Trusted.MirAst.MirTy.unit Trusted.MirAst.ConstLit.zeroSized)))),
        (Trusted.MirAst.StatementKind.storageDead 17)
      ],
      terminator := (Trusted.MirAst.TerminatorKind.goto 6),
      cleanup := false
    } : Trusted.MirAst.BasicBlock),
    ({
      statements := [
        (Trusted.MirAst.StatementKind.storageDead 19),
        (Trusted.MirAst.StatementKind.storageDead 18),
        (Trusted.MirAst.StatementKind.storageLive 35),
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 16 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.constant (Trusted.MirAst.ConstOperand.mk Trusted.MirAst.MirTy.unit Trusted.MirAst.ConstLit.zeroSized)))),
        (Trusted.MirAst.StatementKind.storageDead 35),
        (Trusted.MirAst.StatementKind.storageDead 17),
        (Trusted.MirAst.StatementKind.storageDead 16),
        (Trusted.MirAst.StatementKind.storageLive 37),
        (Trusted.MirAst.StatementKind.storageLive 38),
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 38 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 7 [])))),
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 39 []) (Trusted.MirAst.Rvalue.fakeAddressOf (Trusted.MirAst.Place.mk 2 [Trusted.MirAst.ProjectionElem.deref]))),
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 40 []) (Trusted.MirAst.Rvalue.unaryOp Trusted.MirAst.UnOp.ptrMetadata (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 39 [])))),
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 41 []) (Trusted.MirAst.Rvalue.binaryOp Trusted.MirAst.BinOp.lt (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 38 [])) (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 40 []))))
      ],
      terminator := (Trusted.MirAst.TerminatorKind.assert (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 41 [])) true Trusted.MirAst.AssertKind.boundsCheck 15 Trusted.MirAst.UnwindAction.unreachable),
      cleanup := false
    } : Trusted.MirAst.BasicBlock),
    ({
      statements := [
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 37 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 2 [Trusted.MirAst.ProjectionElem.deref, (Trusted.MirAst.ProjectionElem.index 38)])))),
        (Trusted.MirAst.StatementKind.storageDead 38),
        (Trusted.MirAst.StatementKind.storageLive 42),
        (Trusted.MirAst.StatementKind.storageLive 43),
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 43 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 12 [])))),
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 44 []) (Trusted.MirAst.Rvalue.fakeAddressOf (Trusted.MirAst.Place.mk 2 [Trusted.MirAst.ProjectionElem.deref]))),
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 45 []) (Trusted.MirAst.Rvalue.unaryOp Trusted.MirAst.UnOp.ptrMetadata (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 44 [])))),
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 46 []) (Trusted.MirAst.Rvalue.binaryOp Trusted.MirAst.BinOp.lt (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 43 [])) (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 45 []))))
      ],
      terminator := (Trusted.MirAst.TerminatorKind.assert (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 46 [])) true Trusted.MirAst.AssertKind.boundsCheck 16 Trusted.MirAst.UnwindAction.unreachable),
      cleanup := false
    } : Trusted.MirAst.BasicBlock)
  ]

def body_0_blocks_c1 : _root_.List Trusted.MirAst.BasicBlock :=
  [
    ({
      statements := [
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 42 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 2 [Trusted.MirAst.ProjectionElem.deref, (Trusted.MirAst.ProjectionElem.index 43)])))),
        (Trusted.MirAst.StatementKind.storageDead 43),
        (Trusted.MirAst.StatementKind.storageLive 47),
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 47 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 42 [])))),
        (Trusted.MirAst.StatementKind.storageLive 48),
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 48 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 7 [])))),
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 49 []) (Trusted.MirAst.Rvalue.fakeAddressOf (Trusted.MirAst.Place.mk 2 [Trusted.MirAst.ProjectionElem.deref]))),
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 50 []) (Trusted.MirAst.Rvalue.unaryOp Trusted.MirAst.UnOp.ptrMetadata (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 49 [])))),
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 51 []) (Trusted.MirAst.Rvalue.binaryOp Trusted.MirAst.BinOp.lt (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 48 [])) (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 50 []))))
      ],
      terminator := (Trusted.MirAst.TerminatorKind.assert (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 51 [])) true Trusted.MirAst.AssertKind.boundsCheck 17 Trusted.MirAst.UnwindAction.unreachable),
      cleanup := false
    } : Trusted.MirAst.BasicBlock),
    ({
      statements := [
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 2 [Trusted.MirAst.ProjectionElem.deref, (Trusted.MirAst.ProjectionElem.index 48)]) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 47 [])))),
        (Trusted.MirAst.StatementKind.storageDead 47),
        (Trusted.MirAst.StatementKind.storageDead 48),
        (Trusted.MirAst.StatementKind.storageLive 52),
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 52 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 37 [])))),
        (Trusted.MirAst.StatementKind.storageLive 53),
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 53 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 12 [])))),
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 54 []) (Trusted.MirAst.Rvalue.fakeAddressOf (Trusted.MirAst.Place.mk 2 [Trusted.MirAst.ProjectionElem.deref]))),
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 55 []) (Trusted.MirAst.Rvalue.unaryOp Trusted.MirAst.UnOp.ptrMetadata (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 54 [])))),
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 56 []) (Trusted.MirAst.Rvalue.binaryOp Trusted.MirAst.BinOp.lt (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 53 [])) (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 55 []))))
      ],
      terminator := (Trusted.MirAst.TerminatorKind.assert (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 56 [])) true Trusted.MirAst.AssertKind.boundsCheck 18 Trusted.MirAst.UnwindAction.unreachable),
      cleanup := false
    } : Trusted.MirAst.BasicBlock),
    ({
      statements := [
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 2 [Trusted.MirAst.ProjectionElem.deref, (Trusted.MirAst.ProjectionElem.index 53)]) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 52 [])))),
        (Trusted.MirAst.StatementKind.storageDead 52),
        (Trusted.MirAst.StatementKind.storageDead 53),
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 57 []) (Trusted.MirAst.Rvalue.binaryOp Trusted.MirAst.BinOp.addWithOverflow (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 7 [])) (Trusted.MirAst.Operand.constant (Trusted.MirAst.ConstOperand.mk (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false) (Trusted.MirAst.ConstLit.scalar (BitVec.ofNat 128 1))))))
      ],
      terminator := (Trusted.MirAst.TerminatorKind.assert (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 57 [(Trusted.MirAst.ProjectionElem.field 1 Trusted.MirAst.MirTy.bool)])) false (Trusted.MirAst.AssertKind.overflow Trusted.MirAst.BinOp.add) 19 Trusted.MirAst.UnwindAction.unreachable),
      cleanup := false
    } : Trusted.MirAst.BasicBlock),
    ({
      statements := [
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 7 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 57 [(Trusted.MirAst.ProjectionElem.field 0 (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false))])))),
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 8 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.constant (Trusted.MirAst.ConstOperand.mk Trusted.MirAst.MirTy.unit Trusted.MirAst.ConstLit.zeroSized)))),
        (Trusted.MirAst.StatementKind.storageDead 42),
        (Trusted.MirAst.StatementKind.storageDead 37),
        (Trusted.MirAst.StatementKind.storageDead 13),
        (Trusted.MirAst.StatementKind.storageDead 12),
        (Trusted.MirAst.StatementKind.storageDead 9)
      ],
      terminator := (Trusted.MirAst.TerminatorKind.goto 3),
      cleanup := false
    } : Trusted.MirAst.BasicBlock),
    ({
      statements := [
        (Trusted.MirAst.StatementKind.storageDead 11),
        (Trusted.MirAst.StatementKind.storageDead 10),
        (Trusted.MirAst.StatementKind.storageLive 59),
        (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 0 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.constant (Trusted.MirAst.ConstOperand.mk Trusted.MirAst.MirTy.unit Trusted.MirAst.ConstLit.zeroSized)))),
        (Trusted.MirAst.StatementKind.storageDead 59),
        (Trusted.MirAst.StatementKind.storageDead 9),
        (Trusted.MirAst.StatementKind.storageDead 7),
        (Trusted.MirAst.StatementKind.storageDead 5),
        (Trusted.MirAst.StatementKind.storageDead 2)
      ],
      terminator := Trusted.MirAst.TerminatorKind.return_,
      cleanup := false
    } : Trusted.MirAst.BasicBlock)
  ]

def body_0 : Trusted.MirAst.Body :=
  {
    argumentCount := 1,
    isUnsafe := false,
    locals := (_root_.List.append (_root_.List.append [
          Trusted.MirAst.MirTy.unit,
          (Trusted.MirAst.MirTy.ref Trusted.MirAst.Mutability.mut (Trusted.MirAst.MirTy.vec (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 true))),
          (Trusted.MirAst.MirTy.ref Trusted.MirAst.Mutability.mut (Trusted.MirAst.MirTy.slice (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 true))),
          (Trusted.MirAst.MirTy.ref Trusted.MirAst.Mutability.mut (Trusted.MirAst.MirTy.slice (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 true))),
          (Trusted.MirAst.MirTy.ref Trusted.MirAst.Mutability.mut (Trusted.MirAst.MirTy.vec (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 true))),
          (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false),
          (Trusted.MirAst.MirTy.ref Trusted.MirAst.Mutability.shared (Trusted.MirAst.MirTy.slice (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 true))),
          (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false),
          Trusted.MirAst.MirTy.unit,
          Trusted.MirAst.MirTy.bool,
          (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false),
          (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false),
          (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false),
          (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false),
          (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false),
          (Trusted.MirAst.MirTy.tuple [(Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false), Trusted.MirAst.MirTy.bool])
        ]
        [
          Trusted.MirAst.MirTy.unit,
          Trusted.MirAst.MirTy.bool,
          (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false),
          (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false),
          Trusted.MirAst.MirTy.unit,
          Trusted.MirAst.MirTy.bool,
          (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 true),
          (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false),
          (Trusted.MirAst.MirTy.rawPtr Trusted.MirAst.Mutability.shared (Trusted.MirAst.MirTy.slice (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 true))),
          (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false),
          Trusted.MirAst.MirTy.bool,
          (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 true),
          (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false),
          (Trusted.MirAst.MirTy.rawPtr Trusted.MirAst.Mutability.shared (Trusted.MirAst.MirTy.slice (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 true))),
          (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false),
          Trusted.MirAst.MirTy.bool
        ])
      (_root_.List.append [
          (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false),
          (Trusted.MirAst.MirTy.tuple [(Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false), Trusted.MirAst.MirTy.bool]),
          Trusted.MirAst.MirTy.never,
          Trusted.MirAst.MirTy.unit,
          Trusted.MirAst.MirTy.never,
          (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 true),
          (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false),
          (Trusted.MirAst.MirTy.rawPtr Trusted.MirAst.Mutability.shared (Trusted.MirAst.MirTy.slice (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 true))),
          (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false),
          Trusted.MirAst.MirTy.bool,
          (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 true),
          (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false),
          (Trusted.MirAst.MirTy.rawPtr Trusted.MirAst.Mutability.shared (Trusted.MirAst.MirTy.slice (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 true))),
          (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false),
          Trusted.MirAst.MirTy.bool,
          (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 true)
        ]
        [
          (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false),
          (Trusted.MirAst.MirTy.rawPtr Trusted.MirAst.Mutability.shared (Trusted.MirAst.MirTy.slice (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 true))),
          (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false),
          Trusted.MirAst.MirTy.bool,
          (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 true),
          (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false),
          (Trusted.MirAst.MirTy.rawPtr Trusted.MirAst.Mutability.shared (Trusted.MirAst.MirTy.slice (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 true))),
          (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false),
          Trusted.MirAst.MirTy.bool,
          (Trusted.MirAst.MirTy.tuple [(Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false), Trusted.MirAst.MirTy.bool]),
          Trusted.MirAst.MirTy.never,
          Trusted.MirAst.MirTy.unit,
          Trusted.MirAst.MirTy.never
        ])),
    basicBlocks := (_root_.List.append body_0_blocks_c0
      body_0_blocks_c1),
    identity := (Trusted.MirAst.stringAppend (_root_.String.ofList [(_root_.Char.ofNat 114), (_root_.Char.ofNat 117), (_root_.Char.ofNat 115), (_root_.Char.ofNat 116), (_root_.Char.ofNat 45), (_root_.Char.ofNat 112), (_root_.Char.ofNat 97), (_root_.Char.ofNat 116), (_root_.Char.ofNat 104), (_root_.Char.ofNat 45), (_root_.Char.ofNat 118), (_root_.Char.ofNat 49), (_root_.Char.ofNat 58), (_root_.Char.ofNat 58), (_root_.Char.ofNat 115), (_root_.Char.ofNat 111)])
      (_root_.String.ofList [(_root_.Char.ofNat 108), (_root_.Char.ofNat 117), (_root_.Char.ofNat 116), (_root_.Char.ofNat 105), (_root_.Char.ofNat 111), (_root_.Char.ofNat 110), (_root_.Char.ofNat 58), (_root_.Char.ofNat 58), (_root_.Char.ofNat 115), (_root_.Char.ofNat 111), (_root_.Char.ofNat 114), (_root_.Char.ofNat 116)])),
    isExternal := false,
    abi := Trusted.MirAst.AbiKind.rust
  }

def body_1 : Trusted.MirAst.Body :=
  {
    argumentCount := 1,
    isUnsafe := false,
    locals := (_root_.List.append [
        (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 true),
        (Trusted.MirAst.MirTy.ref Trusted.MirAst.Mutability.shared (Trusted.MirAst.MirTy.slice (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 true))),
        (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false),
        (Trusted.MirAst.MirTy.ref Trusted.MirAst.Mutability.shared (Trusted.MirAst.MirTy.slice (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 true))),
        (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 true),
        (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false),
        (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false),
        Trusted.MirAst.MirTy.bool,
        (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false),
        Trusted.MirAst.MirTy.unit,
        Trusted.MirAst.MirTy.unit,
        Trusted.MirAst.MirTy.bool,
        (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false),
        (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false),
        (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 true),
        (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false)
      ]
      [
        (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false),
        Trusted.MirAst.MirTy.bool,
        Trusted.MirAst.MirTy.unit,
        Trusted.MirAst.MirTy.bool,
        (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 true),
        (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 true),
        (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 true),
        (Trusted.MirAst.MirTy.tuple [(Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false), Trusted.MirAst.MirTy.bool]),
        Trusted.MirAst.MirTy.never,
        Trusted.MirAst.MirTy.unit,
        Trusted.MirAst.MirTy.never
      ]),
    basicBlocks := [
      ({
        statements := [
          (Trusted.MirAst.StatementKind.storageLive 2),
          (Trusted.MirAst.StatementKind.storageLive 3),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 3 []) (Trusted.MirAst.Rvalue.ref Trusted.MirAst.Mutability.shared (Trusted.MirAst.Place.mk 1 [Trusted.MirAst.ProjectionElem.deref])))
        ],
        terminator := (Trusted.MirAst.TerminatorKind.coreCall Trusted.MirAst.CoreCallOp.sliceLen [
            (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 3 []))
          ] (Trusted.MirAst.Place.mk 2 []) (some 1) Trusted.MirAst.UnwindAction.unreachable),
        cleanup := false
      } : Trusted.MirAst.BasicBlock),
      ({
        statements := [
          (Trusted.MirAst.StatementKind.storageDead 3),
          (Trusted.MirAst.StatementKind.storageLive 4),
          (Trusted.MirAst.StatementKind.storageLive 5),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 5 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.constant (Trusted.MirAst.ConstOperand.mk (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false) (Trusted.MirAst.ConstLit.scalar (BitVec.ofNat 128 0)))))),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 6 []) (Trusted.MirAst.Rvalue.unaryOp Trusted.MirAst.UnOp.ptrMetadata (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 1 [])))),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 7 []) (Trusted.MirAst.Rvalue.binaryOp Trusted.MirAst.BinOp.lt (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 5 [])) (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 6 []))))
        ],
        terminator := (Trusted.MirAst.TerminatorKind.assert (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 7 [])) true Trusted.MirAst.AssertKind.boundsCheck 2 Trusted.MirAst.UnwindAction.unreachable),
        cleanup := false
      } : Trusted.MirAst.BasicBlock),
      ({
        statements := [
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 4 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 1 [Trusted.MirAst.ProjectionElem.deref, (Trusted.MirAst.ProjectionElem.index 5)])))),
          (Trusted.MirAst.StatementKind.storageDead 5),
          (Trusted.MirAst.StatementKind.storageLive 8),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 8 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.constant (Trusted.MirAst.ConstOperand.mk (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false) (Trusted.MirAst.ConstLit.scalar (BitVec.ofNat 128 1)))))),
          (Trusted.MirAst.StatementKind.storageLive 9)
        ],
        terminator := (Trusted.MirAst.TerminatorKind.goto 3),
        cleanup := false
      } : Trusted.MirAst.BasicBlock),
      ({
        statements := [
          (Trusted.MirAst.StatementKind.storageLive 11),
          (Trusted.MirAst.StatementKind.storageLive 12),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 12 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 8 [])))),
          (Trusted.MirAst.StatementKind.storageLive 13),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 13 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 2 [])))),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 11 []) (Trusted.MirAst.Rvalue.binaryOp Trusted.MirAst.BinOp.lt (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 12 [])) (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 13 []))))
        ],
        terminator := (Trusted.MirAst.TerminatorKind.switchInt
          (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 11 []))
          (Trusted.MirAst.SwitchTargets.mk
            [
              ((BitVec.ofNat 128 0), 10)
            ]
            4)),
        cleanup := false
      } : Trusted.MirAst.BasicBlock),
      ({
        statements := [
          (Trusted.MirAst.StatementKind.storageDead 13),
          (Trusted.MirAst.StatementKind.storageDead 12),
          (Trusted.MirAst.StatementKind.storageLive 14),
          (Trusted.MirAst.StatementKind.storageLive 15),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 15 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 8 [])))),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 16 []) (Trusted.MirAst.Rvalue.unaryOp Trusted.MirAst.UnOp.ptrMetadata (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 1 [])))),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 17 []) (Trusted.MirAst.Rvalue.binaryOp Trusted.MirAst.BinOp.lt (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 15 [])) (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 16 []))))
        ],
        terminator := (Trusted.MirAst.TerminatorKind.assert (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 17 [])) true Trusted.MirAst.AssertKind.boundsCheck 5 Trusted.MirAst.UnwindAction.unreachable),
        cleanup := false
      } : Trusted.MirAst.BasicBlock),
      ({
        statements := [
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 14 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 1 [Trusted.MirAst.ProjectionElem.deref, (Trusted.MirAst.ProjectionElem.index 15)])))),
          (Trusted.MirAst.StatementKind.storageDead 15),
          (Trusted.MirAst.StatementKind.storageLive 18),
          (Trusted.MirAst.StatementKind.storageLive 19),
          (Trusted.MirAst.StatementKind.storageLive 20),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 20 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 14 [])))),
          (Trusted.MirAst.StatementKind.storageLive 21),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 21 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 4 [])))),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 19 []) (Trusted.MirAst.Rvalue.binaryOp Trusted.MirAst.BinOp.gt (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 20 [])) (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 21 []))))
        ],
        terminator := (Trusted.MirAst.TerminatorKind.switchInt
          (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 19 []))
          (Trusted.MirAst.SwitchTargets.mk
            [
              ((BitVec.ofNat 128 0), 7)
            ]
            6)),
        cleanup := false
      } : Trusted.MirAst.BasicBlock),
      ({
        statements := [
          (Trusted.MirAst.StatementKind.storageDead 21),
          (Trusted.MirAst.StatementKind.storageDead 20),
          (Trusted.MirAst.StatementKind.storageLive 22),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 22 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 14 [])))),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 4 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 22 [])))),
          (Trusted.MirAst.StatementKind.storageDead 22),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 18 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.constant (Trusted.MirAst.ConstOperand.mk Trusted.MirAst.MirTy.unit Trusted.MirAst.ConstLit.zeroSized))))
        ],
        terminator := (Trusted.MirAst.TerminatorKind.goto 8),
        cleanup := false
      } : Trusted.MirAst.BasicBlock),
      ({
        statements := [
          (Trusted.MirAst.StatementKind.storageDead 21),
          (Trusted.MirAst.StatementKind.storageDead 20),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 18 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.constant (Trusted.MirAst.ConstOperand.mk Trusted.MirAst.MirTy.unit Trusted.MirAst.ConstLit.zeroSized))))
        ],
        terminator := (Trusted.MirAst.TerminatorKind.goto 8),
        cleanup := false
      } : Trusted.MirAst.BasicBlock),
      ({
        statements := [
          (Trusted.MirAst.StatementKind.storageDead 19),
          (Trusted.MirAst.StatementKind.storageDead 18),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 23 []) (Trusted.MirAst.Rvalue.binaryOp Trusted.MirAst.BinOp.addWithOverflow (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 8 [])) (Trusted.MirAst.Operand.constant (Trusted.MirAst.ConstOperand.mk (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false) (Trusted.MirAst.ConstLit.scalar (BitVec.ofNat 128 1))))))
        ],
        terminator := (Trusted.MirAst.TerminatorKind.assert (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 23 [(Trusted.MirAst.ProjectionElem.field 1 Trusted.MirAst.MirTy.bool)])) false (Trusted.MirAst.AssertKind.overflow Trusted.MirAst.BinOp.add) 9 Trusted.MirAst.UnwindAction.unreachable),
        cleanup := false
      } : Trusted.MirAst.BasicBlock),
      ({
        statements := [
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 8 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 23 [(Trusted.MirAst.ProjectionElem.field 0 (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false))])))),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 10 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.constant (Trusted.MirAst.ConstOperand.mk Trusted.MirAst.MirTy.unit Trusted.MirAst.ConstLit.zeroSized)))),
          (Trusted.MirAst.StatementKind.storageDead 14),
          (Trusted.MirAst.StatementKind.storageDead 11)
        ],
        terminator := (Trusted.MirAst.TerminatorKind.goto 3),
        cleanup := false
      } : Trusted.MirAst.BasicBlock),
      ({
        statements := [
          (Trusted.MirAst.StatementKind.storageDead 13),
          (Trusted.MirAst.StatementKind.storageDead 12),
          (Trusted.MirAst.StatementKind.storageLive 25),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 9 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.constant (Trusted.MirAst.ConstOperand.mk Trusted.MirAst.MirTy.unit Trusted.MirAst.ConstLit.zeroSized)))),
          (Trusted.MirAst.StatementKind.storageDead 25),
          (Trusted.MirAst.StatementKind.storageDead 11),
          (Trusted.MirAst.StatementKind.storageDead 9),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 0 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 4 [])))),
          (Trusted.MirAst.StatementKind.storageDead 8),
          (Trusted.MirAst.StatementKind.storageDead 4),
          (Trusted.MirAst.StatementKind.storageDead 2)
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
      body_1
    ],
    overflowChecks := true,
    panicStrategy := Trusted.MirAst.PanicStrategy.abort,
    hasLocalPanicHandler := false
  }

end Captured

end
