/-
 * Copyright 2026 The Android Open Source Project
 *
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 *      https://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 -/

import proofs.KotlinJvmEquiv.InfoItemUi

namespace UiApp.KotlinJvmVerification
open UiApp.KotlinJvmBytecode
open UiApp.InfoItemUiModel
open ComposeJvm

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

theorem infoRunThreePass_of_parts (isEditing isChecked : Bool) (s : String)
    (hp1 hp2 : InfoHeap) (jh1 jh2 : Jvm.JvmHeap InfoExt)
    (h1 : (Jvm.runJvmResFast (infoHooks (fun _ _ _ _ _ => none) infoExecMid) 300
        CellUniverseInfoItemKt_InfoItem_prog 0
        CellUniverseInfoItemKt_InfoItem_prog (infoInitState isEditing isChecked s)).map
        (fun p => (p.1, beginRecomposeHeap p.2.heap, p.2.jvmHeap)) =
      some (.unit, hp1, jh1))
    (h2 : (Jvm.runJvmResFast (infoHooks (fun _ _ _ _ _ => none) infoExecMid) 300
        CellUniverseInfoItemKt_InfoItem_prog 0
        CellUniverseInfoItemKt_InfoItem_prog (infoInitState isEditing isChecked s hp1 jh1)).map
        (fun p => (p.1, p.2.heap.skipped, p.2.heap.rootNodes, beginRecomposeHeap p.2.heap, p.2.jvmHeap)) =
      some (.unit, true, [], hp2, jh2))
    (h3 : (Jvm.runJvmResFast (infoHooks (fun _ _ _ _ _ => none) infoExecMid) 300
        CellUniverseInfoItemKt_InfoItem_prog 0
        CellUniverseInfoItemKt_InfoItem_prog (infoInitState (!isEditing) isChecked s hp2 jh2)).map
        (fun p => (p.1, p.2.heap.skipped, p.2.heap.rootNodes)) =
      some (.unit, false, infoItemUi (!isEditing) isChecked s)) :
    infoRunThreePass isEditing isChecked s =
      some (.unit, .unit, .unit, true, [], false, infoItemUi (!isEditing) isChecked s) := by
  unfold infoRunThreePass
  dsimp only
  cases hr1 : Jvm.runJvmResFast (infoHooks (fun _ _ _ _ _ => none) infoExecMid) 300
      CellUniverseInfoItemKt_InfoItem_prog 0
      CellUniverseInfoItemKt_InfoItem_prog (infoInitState isEditing isChecked s) with
  | none => simp [hr1] at h1
  | some p1 =>
    rcases p1 with ⟨r1, st1⟩
    simp only [hr1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, hhp1, hjh1⟩
    dsimp only
    rw [hhp1, hjh1]
    cases hr2 : Jvm.runJvmResFast (infoHooks (fun _ _ _ _ _ => none) infoExecMid) 300
        CellUniverseInfoItemKt_InfoItem_prog 0
        CellUniverseInfoItemKt_InfoItem_prog (infoInitState isEditing isChecked s hp1 jh1) with
    | none => simp [hr2] at h2
    | some p2 =>
      rcases p2 with ⟨r2, st2⟩
      simp only [hr2, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h2
      rcases h2 with ⟨rfl, hsk2, hrn2, hhp2, hjh2⟩
      dsimp only
      rw [hhp2, hjh2]
      cases hr3 : Jvm.runJvmResFast (infoHooks (fun _ _ _ _ _ => none) infoExecMid) 300
          CellUniverseInfoItemKt_InfoItem_prog 0
          CellUniverseInfoItemKt_InfoItem_prog (infoInitState (!isEditing) isChecked s hp2 jh2) with
      | none => simp [hr3] at h3
      | some p3 =>
        rcases p3 with ⟨r3, st3⟩
        simp only [hr3, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h3
        rcases h3 with ⟨rfl, hsk3, hrn3⟩
        dsimp only
        simp only [hsk2, hrn2, hsk3, hrn3]

private def skipLam0Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemKt.InfoItem$lambda$0:(Lcom/alexvanyo/composelife/ui/util/TargetState;Lcom/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemContent;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def skipLam000Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemKt.InfoItem$lambda$0$0$0:(Lcom/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemContent;)Lkotlin/Unit;"

private def skipLam010Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemKt.InfoItem$lambda$0$1$0:(Landroidx/compose/ui/semantics/SemanticsPropertyReceiver;)Lkotlin/Unit;"

private def skipLam021Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemKt.InfoItem$lambda$0$2$1:(Lcom/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemContent;ZLandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def skipSingletonLamSig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/app/info/ComposableSingletons$CellUniverseInfoItemKt._get_lambda_1574566822_$lambda$0:(ZLandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def infoPass1JvmHeapFT : Jvm.JvmHeap InfoExt :=
  { statics :=
      [("com/alexvanyo/composelife/ui/app/info/ComposableSingletons$CellUniverseInfoItemKt",
        "lambda$1574566822", .ext (.composableLambda 1574566822 skipSingletonLamSig 2 3))] }

def infoPass1JvmHeapTrue : Jvm.JvmHeap InfoExt :=
  { statics :=
      [("com/alexvanyo/composelife/ui/app/info/ComposableSingletons$CellUniverseInfoItemKt",
        "lambda$1574566822", .ext (.composableLambda 1574566822 skipSingletonLamSig 3 3))] }

private def skipLam1Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemKt.InfoItem$lambda$1:(Landroidx/compose/foundation/layout/ColumnScope;Lcom/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemContent;Lcom/alexvanyo/composelife/ui/util/TargetState;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def skipLam1Caps (isEditing : Bool) : List InfoVal :=
  [.ext .columnScope, .ext (.user (.contentObj 0)), .ext (.user (.targetState isEditing)),
   .ext (.modifier []), .i32 0, .i32 0]

def infoPass1HeapFF (s : String) : InfoHeap :=
  { composer :=
      { inserting := false
        groups :=
          [ { path := [(0, 1523818210)]
              key := 1523818210
              slots :=
                [.ext .columnScope, .ext (.user (.contentObj 0)), .ext (.user (.targetState false)),
                 .ext (.modifier []), .ext (.composableLambda 1088402440 skipLam0Sig 0 2)]
              restartClosure? := some (.ext (.lambda skipLam1Sig 1 2)) } ] }
    lambdas :=
      [ (1, skipLam1Sig, skipLam1Caps false)
      , (0, skipLam0Sig, [.ext (.user (.targetState false)), .ext (.user (.contentObj 0))]) ]
    nextLambdaId := 2
    updateScopeLambda := some skipLam1Sig
    user := { isChecked := false, labelText := s, lastTextEditingArg := none } }

def infoPass2HeapFF (s : String) : InfoHeap :=
  let hp1 := infoPass1HeapFF s
  { hp1 with
    composer :=
      { hp1.composer with
        groups :=
          [ { path := [(0, 1523818210)]
              key := 1523818210
              slots :=
                [.ext .columnScope, .ext (.user (.contentObj 0)), .ext (.user (.targetState false)),
                 .ext (.modifier []), .ext (.composableLambda 1088402440 skipLam0Sig 0 2)]
              restartClosure? := some (.ext (.lambda skipLam1Sig 2 2)) } ] }
    lambdas := (2, skipLam1Sig, skipLam1Caps false) :: hp1.lambdas
    nextLambdaId := 3 }

def infoPass1HeapFT (s : String) : InfoHeap :=
  { composer :=
      { inserting := false
        groups :=
          [ { path := [(0, 1523818210)]
              key := 1523818210
              slots :=
                [.ext .columnScope, .ext (.user (.contentObj 0)), .ext (.user (.targetState false)),
                 .ext (.modifier []), .ext (.composableLambda 1088402440 skipLam0Sig 0 2),
                 .ext (.lambda skipLam010Sig 1 1), .i32 0,
                 .ext (.composableLambda 1787049282 skipLam021Sig 3 3), .i32 0]
              restartClosure? := some (.ext (.lambda skipLam1Sig 4 2)) }
          , { path := [(0, 1889443986), (0, 1523818210)], key := 1889443986 }
          , { path := [(1, -1712464900), (0, 1523818210)], key := -1712464900 }
          , { path := [(2, 1865839120), (0, 1523818210)], key := 1865839120 } ] }
    lambdas :=
      [ (4, skipLam1Sig, skipLam1Caps false)
      , (3, skipLam021Sig, [.ext (.user (.contentObj 0))])
      , (2, skipSingletonLamSig, [])
      , (1, skipLam010Sig, [])
      , (0, skipLam0Sig, [.ext (.user (.targetState false)), .ext (.user (.contentObj 0))]) ]
    nextLambdaId := 5
    updateScopeLambda := some skipLam1Sig
    user := { isChecked := true, labelText := s, lastTextEditingArg := some false } }

def infoPass2HeapFT (s : String) : InfoHeap :=
  let hp1 := infoPass1HeapFT s
  { hp1 with
    composer :=
      { hp1.composer with
        groups :=
          [ { path := [(0, 1523818210)]
              key := 1523818210
              slots :=
                [.ext .columnScope, .ext (.user (.contentObj 0)), .ext (.user (.targetState false)),
                 .ext (.modifier []), .ext (.composableLambda 1088402440 skipLam0Sig 0 2),
                 .ext (.lambda skipLam010Sig 1 1), .i32 0,
                 .ext (.composableLambda 1787049282 skipLam021Sig 3 3), .i32 0]
              restartClosure? := some (.ext (.lambda skipLam1Sig 5 2)) }
          , { path := [(0, 1889443986), (0, 1523818210)], key := 1889443986 }
          , { path := [(1, -1712464900), (0, 1523818210)], key := -1712464900 }
          , { path := [(2, 1865839120), (0, 1523818210)], key := 1865839120 } ] }
    lambdas := (5, skipLam1Sig, skipLam1Caps false) :: hp1.lambdas
    nextLambdaId := 6 }

theorem infoRunThreePass_ff (s : String) :
    infoRunThreePass false false s = some (.unit, .unit, .unit, true, [], false, infoItemUi true false s) :=
  infoRunThreePass_of_parts false false s (infoPass1HeapFF s) (infoPass2HeapFF s) {} {} (by jvm_rfl) (by jvm_rfl) (by jvm_rfl)

def infoPass1HeapTrue (isChecked : Bool) (s : String) : InfoHeap :=
  { composer :=
      { inserting := false
        groups :=
          [ { path := [(0, 1523818210)]
              key := 1523818210
              slots :=
                [.ext .columnScope, .ext (.user (.contentObj 0)), .ext (.user (.targetState true)),
                 .ext (.modifier []), .ext (.composableLambda 1088402440 skipLam0Sig 0 2),
                 .ext (.lambda skipLam010Sig 2 1), .i32 1,
                 .ext (.composableLambda 1787049282 skipLam021Sig 4 3), .i32 1]
              restartClosure? := some (.ext (.lambda skipLam1Sig 5 2)) }
          , { path := [(0, 1889079829), (0, 1523818210)]
              key := 1889079829
              slots := [.ext (.user (.contentObj 0)), .ext (.lambda skipLam000Sig 1 0)] }
          , { path := [(1, -1712548507), (0, 1523818210)], key := -1712548507 }
          , { path := [(2, 1865591399), (0, 1523818210)], key := 1865591399 } ] }
    lambdas :=
      [ (5, skipLam1Sig, skipLam1Caps true)
      , (4, skipLam021Sig, [.ext (.user (.contentObj 0))])
      , (3, skipSingletonLamSig, [])
      , (2, skipLam010Sig, [])
      , (1, skipLam000Sig, [.ext (.user (.contentObj 0))])
      , (0, skipLam0Sig, [.ext (.user (.targetState true)), .ext (.user (.contentObj 0))]) ]
    nextLambdaId := 6
    updateScopeLambda := some skipLam1Sig
    user := { isChecked := isChecked, labelText := s, lastTextEditingArg := some true } }

def infoPass2HeapTrue (isChecked : Bool) (s : String) : InfoHeap :=
  let hp1 := infoPass1HeapTrue isChecked s
  { hp1 with
    composer :=
      { hp1.composer with
        groups :=
          [ { path := [(0, 1523818210)]
              key := 1523818210
              slots :=
                [.ext .columnScope, .ext (.user (.contentObj 0)), .ext (.user (.targetState true)),
                 .ext (.modifier []), .ext (.composableLambda 1088402440 skipLam0Sig 0 2),
                 .ext (.lambda skipLam010Sig 2 1), .i32 1,
                 .ext (.composableLambda 1787049282 skipLam021Sig 4 3), .i32 1]
              restartClosure? := some (.ext (.lambda skipLam1Sig 6 2)) }
          , { path := [(0, 1889079829), (0, 1523818210)]
              key := 1889079829
              slots := [.ext (.user (.contentObj 0)), .ext (.lambda skipLam000Sig 1 0)] }
          , { path := [(1, -1712548507), (0, 1523818210)], key := -1712548507 }
          , { path := [(2, 1865591399), (0, 1523818210)], key := 1865591399 } ] }
    lambdas := (6, skipLam1Sig, skipLam1Caps true) :: hp1.lambdas
    nextLambdaId := 7 }

end UiApp.KotlinJvmVerification
