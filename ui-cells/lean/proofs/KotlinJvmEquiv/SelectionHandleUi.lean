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

import Jvm.Proofs
import ComposeJvmSemantics
import KotlinJvmBytecode

namespace UiCells.KotlinJvmVerification
open UiCells.KotlinJvmBytecode
open ComposeJvm

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

/-- Domain extension for `SelectionHandleKt`. -/
inductive SelHandleUserExt where
  | dpState (dp : Float32)
  | boxedDp (dp : Float32)
  | circleShape
  | singletonsObj
  deriving DecidableEq, Repr, Inhabited

abbrev SelHandleExt := ComposeExt SelHandleUserExt
abbrev SelHandleHeap := ComposeHeap SelHandleUserExt Unit

def selHandleSingletonLamSig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/ComposableSingletons$SelectionHandleKt._get_lambda__1272467086_$lambda$0:(Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

/-- Active composer heap for standalone composable lambda invocation (inside an active parent group). -/
def selHandleLambdaInitHeap : SelHandleHeap :=
  { composer := Compose.startRestartGroup {} 0, user := () }

private def selHandleDescArity (cls method desc : String) : Option Nat :=
  match method with
  | "<init>" | "endDefaults" | "endNode" | "endRestartGroup" | "getApplier"
  | "getApplyOnDeactivatedNodeAssertion" | "getCenter" | "getCircleShape" | "getConstructor"
  | "getCurrentCompositionLocalMap" | "getDefaultsInvalid" | "getInserting"
  | "getLambda$-1272467086$ComposeLife_ui_cells" | "getSecondary-0d7_KjU"
  | "getSetCompositeKeyHash" | "getSetMeasurePolicy" | "getSetModifier"
  | "getSetResolvedCompositionLocals" | "getValue" | "invalidApplier" | "isTraceInProgress"
  | "skipToGroupEnd" | "startDefaults" | "startReusableNode" | "traceEventEnd" | "unbox-impl"
  | "useNode" => some 0
  | "SelectionHandle_FNF3uiM$lambda$0$0" | "SelectionHandle_FNF3uiM$lambda$0$1" | "changed"
  | "constructor-impl" | "createNode" | "hashCode" | "sourceInformationMarkerEnd"
  | "startRestartGroup" | "updateChangedFlags" | "updateScope" | "valueOf" => some 1
  | "getColorScheme" | "getCurrentCompositeKeyHashCode" | "materializeModifier"
  | "maybeCachedBoxMeasurePolicy" | "reconcile-impl" | "shouldExecute" | "size-3ABfNKs"
  | "sourceInformation" => some 2
  | "composableLambdaInstance" | "set-impl" | "sourceInformationMarkerStart" => some 3
  | "traceEventStart" => some 4
  | "SelectionHandle-FNF3uiM" => some 6
  | "animateDpAsState-AjpBEmI" => some 7
  | "Surface-T9BRK9s" => some 11
  | "LambdaMetafactory" =>
    if cls == "<invokedynamic-packed>" then
      some (if desc == "()Lkotlin/jvm/functions/Function2;" then 2 else 82)
    else none
  | _ => none

/-- Compose JVM hooks for `SelectionHandleKt` and `ComposableSingletons$SelectionHandleKt`:
    threads `(st.jvmHeap, st.heap)` through `runSurfaceContent`, preserves exact `color`,
    captures actual `recomposeArgs`, and fails closed (`none`) on child failure. -/
def selHandleHooksWith
    (runSurfaceContent : String → Jvm.JvmHeap SelHandleExt → SelHandleHeap →
      Option (List UiNode × Jvm.JvmHeap SelHandleExt × SelHandleHeap))
    (runDpGetter : List Jvm.JvmInstr → List (Jvm.JvmVal SelHandleExt) →
      Jvm.JvmHeap SelHandleExt → SelHandleHeap →
      Option (Option (Jvm.JvmVal SelHandleExt) × Jvm.JvmHeap SelHandleExt × SelHandleHeap) :=
      fun _ _ _ _ => none) : Jvm.JvmHooks SelHandleExt SelHandleHeap :=
  mkComposeHooks
    (userCheckCast := fun cls u =>
      match u, cls with
      | .boxedDp _, "androidx/compose/ui/unit/Dp" => some (.ext (.user u))
      | .circleShape, "androidx/compose/ui/graphics/Shape" => some (.ext (.user u))
      | _, _ => none)
    (descArity := selHandleDescArity)
    (userGetStatic := fun st cls field _ =>
      match cls, field with
      | "com/alexvanyo/composelife/ui/cells/ComposableSingletons$SelectionHandleKt", "INSTANCE" =>
        some (.ext (.user .singletonsObj))
      | "com/alexvanyo/composelife/ui/cells/ComposableSingletons$SelectionHandleKt", "lambda$-1272467086" =>
        some .null
      | _, _ => st.jvmHeap.getStatic? cls field)
    (userInvokeInterface := fun st cls method _ args =>
      match cls, method, args with
      | "androidx/compose/runtime/State", "getValue", [.ext (.user (.dpState d))] =>
        some (some (.ext (.user (.boxedDp d))), st.jvmHeap, st.heap)
      | _, _, _ => none)
    (userInvokeSpecial := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/ui/cells/ComposableSingletons$SelectionHandleKt", "<init>", [recv] =>
        if recv.isRef && !recv.isNull then some (none, st.jvmHeap, st.heap) else none
      | _, _, _ => none)
    (userInvokeVirtual := fun st cls method _ args =>
      match cls, method, args with
      | "androidx/compose/ui/unit/Dp", "unbox-impl", [.ext (.user (.boxedDp d))] =>
        some (some (.f32 d), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/cells/ComposableSingletons$SelectionHandleKt",
          "getLambda$-1272467086$ComposeLife_ui_cells", [.ext (.user .singletonsObj)] =>
        some (some (.ext (.composableLambda 3022500210 selHandleSingletonLamSig 0)), st.jvmHeap, st.heap)
      | _, _, _ => none)
    (userInvokeStatic := fun st cls method _ args =>
      match cls, method, args with
      | "androidx/compose/animation/core/AnimateAsStateKt", "animateDpAsState-AjpBEmI",
          [.f32 d, _, _, _, .ext .composer, .i32 _, .i32 dfltMask] =>
        if (dfltMask &&& 1) != 0 then none
        else some (some (.ext (.user (.dpState d))), st.jvmHeap, st.heap)
      | "androidx/compose/foundation/shape/RoundedCornerShapeKt", "getCircleShape", [] =>
        some (some (.ext (.user .circleShape)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/cells/SelectionHandleKt", "SelectionHandle_FNF3uiM$lambda$0$0", args =>
        runDpGetter SelectionHandleKt_SelectionHandle_FNF3uiM_lambda_0_0_prog args st.jvmHeap st.heap
      | "com/alexvanyo/composelife/ui/cells/SelectionHandleKt", "SelectionHandle_FNF3uiM$lambda$0$1", args =>
        runDpGetter SelectionHandleKt_SelectionHandle_FNF3uiM_lambda_0_1_prog args st.jvmHeap st.heap
      | "androidx/compose/material3/SurfaceKt", "Surface-T9BRK9s",
          [modVal, .ext (.user .circleShape), .i64 color, _, _, .f32 elev, _, contentVal,
            .ext .composer, .i32 _, .i32 defaultMask] =>
        -- Verified/required params: modifier (1), shape (2), color (4), shadowElevation (32), content (128) -> 167.
        if (defaultMask &&& 167) != 0 then none
        else match extractMods? modVal, contentVal with
        | some baseMods, .ext (.composableLambda _ t _ _) | some baseMods, .ext (.lambda t _ _) =>
          match runSurfaceContent t st.jvmHeap st.heap with
          | some (children, jh', hp') =>
            let props :=
              [ ("shape", "CircleShape"),
                ("color", toString color),
                ("isSecondaryColor", if color == 0xFF625B7100000000 then "true" else "false") ]
            let mods := baseMods ++ [.custom "shadowElevation" [toString elev.toBits]]
            some (none, jh', emitNode hp' (.custom "Surface" props mods children))
          | none => none
        | _, _ => none
      | "com/alexvanyo/composelife/ui/cells/SelectionHandleKt", "SelectionHandle-FNF3uiM", _ =>
        some (none, st.jvmHeap, recordRecompose st.heap args)
      | _, _, _ => none)

/-- Base hooks for `ComposableSingletons$SelectionHandleKt` and `Dp` delegate leaf methods. -/
def selHandleBaseHooks : Jvm.JvmHooks SelHandleExt SelHandleHeap :=
  selHandleHooksWith (fun _ _ _ => none)

/-- Real lifted execution of `ComposableSingletons$SelectionHandleKt`'s empty Surface content lambda,
    threading `(jh, hp)` and failing closed (`none`) on unknown target or child failure. -/
def selHandleExecSingleton (target : String)
    (jh : Jvm.JvmHeap SelHandleExt) (hp : SelHandleHeap) :
    Option (List UiNode × Jvm.JvmHeap SelHandleExt × SelHandleHeap) :=
  let innerHp : SelHandleHeap := { hp with frameStack := [], rootNodes := [] }
  if target == selHandleSingletonLamSig then
    match Jvm.runJvmResFast selHandleBaseHooks 40
        ComposableSingletons_SelectionHandleKt__get_lambda__1272467086__lambda_0_prog 0
        ComposableSingletons_SelectionHandleKt__get_lambda__1272467086__lambda_0_prog
        (initComposeState [(0, .ext .composer), (1, .i32 0)] innerHp jh) with
    | some (_, endSt) =>
      let hp' : SelHandleHeap :=
        { hp with
          composer := endSt.heap.composer
          lambdas := endSt.heap.lambdas
          nextLambdaId := endSt.heap.nextLambdaId }
      some (endSt.heap.rootNodes, endSt.jvmHeap, hp')
    | none => none
  else none

/-- Compose JVM hooks for `SelectionHandleKt` wired to real lifted `lambda$0$0`/`lambda$0$1` and singleton bytecode. -/
def selHandleHooks : Jvm.JvmHooks SelHandleExt SelHandleHeap :=
  selHandleHooksWith selHandleExecSingleton (evalLiftedStatic selHandleBaseHooks 20)

private def expectedSelectionHandleUi (isActive : Bool) (color : UInt64) : List UiNode :=
  [.layout "Box" [.sizeDp (Jvm.i32ToFloat32 48).toBits]
    [.custom "Surface"
      [("shape", "CircleShape"),
       ("color", toString color),
       ("isSecondaryColor", if color == 0xFF625B7100000000 then "true" else "false")]
      [.sizeDp (Jvm.i32ToFloat32 (if isActive then 24 else 16)).toBits,
       .custom "shadowElevation" [toString (Jvm.i32ToFloat32 (if isActive then 4 else 0)).toBits]] []]]

private theorem selHandle_singleton_empty_equiv :
    ∃ endSt,
      Jvm.runJvmRes selHandleBaseHooks 40
        ComposableSingletons_SelectionHandleKt__get_lambda__1272467086__lambda_0_prog
        (initComposeState [(0, .ext .composer), (1, .i32 0)] selHandleLambdaInitHeap) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = [] :=
  runComposeUi_ui (sk := false) (hasUpd := false) rfl rfl

/-- UI Theorem 1: `SelectionHandle` wraps a `CircleShape` `Surface` (content verified empty via lifted singleton)
    inside a `48.dp` touch-target `Box`, expanding from `16.dp / 0.dp` (inactive) to `24.dp / 4.dp` (active),
    resolving `MaterialTheme.colorScheme.secondary` (`0xFF625B7100000000`) when `defMask = 4` AND preserving arbitrary
    caller-supplied `customColor : UInt64` when `defMask = 0`. -/
theorem selectionHandle_ui_tree_equiv (isActive useDefaultColor : Bool) (customColor : UInt64) :
    let defMask : UInt32 := if useDefaultColor then 4 else 0
    let resolvedColor : UInt64 := if useDefaultColor then 0xFF625B7100000000 else customColor
    ∃ endSt,
      Jvm.runJvmRes selHandleHooks 460 SelectionHandleKt_SelectionHandle_prog
        (initComposeState
          [(0, .i32 (if isActive then 1 else 0)), (1, .ext (.modifier [])), (2, .i64 customColor),
           (4, .ext .composer), (5, .i32 0), (6, .i32 defMask)]) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes = expectedSelectionHandleUi isActive resolvedColor ∧
      endSt.heap.updateScopeLambda.isSome = true := by
  cases isActive <;> cases useDefaultColor <;> exact runComposeUi_ui_and_updateScope (sk := false) rfl rfl

private def selHandleInitState (isActive : Bool) (customColor : UInt64) (defMask : UInt32)
    (hp : SelHandleHeap := { user := () }) (jh : Jvm.JvmHeap SelHandleExt := {}) :
    Jvm.JvmState SelHandleExt SelHandleHeap :=
  initComposeState
    [(0, .i32 (if isActive then 1 else 0)), (1, .ext (.modifier [])), (2, .i64 customColor),
     (4, .ext .composer), (5, .i32 0), (6, .i32 defMask)]
    hp jh

private def selHandleCheckPass1 (isActive : Bool) (customColor : UInt64) :
    Option (Compose.GroupPath × Int32 × Option (Jvm.JvmVal SelHandleExt) × Bool × Bool × List (Jvm.JvmVal SelHandleExt)) :=
  match Jvm.runJvmResFast selHandleHooks 460 SelectionHandleKt_SelectionHandle_prog 0
      SelectionHandleKt_SelectionHandle_prog (selHandleInitState isActive customColor 0) with
  | some (.unit, st1) =>
    match st1.heap.composer.groups with
    | g :: _ => some (g.path, g.key, g.dataKey?, g.dirty, st1.heap.composer.traceEnabled, g.slots.take 3)
    | [] => none
  | _ => none

private def selHandleExpectedPass1 (isActive : Bool) (customColor : UInt64) :
    Compose.GroupPath × Int32 × Option (Jvm.JvmVal SelHandleExt) × Bool × Bool × List (Jvm.JvmVal SelHandleExt) :=
  ([(0, 1614444979)], 1614444979, none, false, false,
    [.i32 (if isActive then 1 else 0), .ext (.modifier []), .i64 customColor])

private theorem selHandle_pass2_skip_case (isActive : Bool) (customColor : UInt64)
    (hp1 : SelHandleHeap) (jh1 : Jvm.JvmHeap SelHandleExt)
    (g : Compose.GroupEntry (Jvm.JvmVal SelHandleExt))
    (restGroups : List (Compose.GroupEntry (Jvm.JvmVal SelHandleExt)))
    (restSlots : List (Jvm.JvmVal SelHandleExt))
    (hgrps : hp1.composer.groups = g :: restGroups)
    (hpath : g.path = [(0, 1614444979)])
    (hkey : g.key = 1614444979)
    (hdata : g.dataKey? = none)
    (hdirty : g.dirty = false)
    (htrace : hp1.composer.traceEnabled = false)
    (hslots : g.slots = .i32 (if isActive then 1 else 0) :: .ext (.modifier []) :: .i64 customColor :: restSlots) :
    ∃ st2,
      Jvm.runJvmRes selHandleHooks 460 SelectionHandleKt_SelectionHandle_prog
        (selHandleInitState isActive customColor 0 (beginRecomposeHeap hp1) jh1) = some (.unit, st2) ∧
      st2.heap.skipped = true ∧
      st2.heap.rootNodes = [] := by
  cases hp1 with | mk comp fs rn lam nlam nis sk upd rc ra cd ts usr =>
  cases comp with | mk ins grps gs tco sc nsc tr =>
  cases g with | mk gp gk gdk gsl gdsl gdi gdd grd gdr grc =>
  dsimp only at hgrps hpath hkey hdata hdirty htrace hslots
  subst hgrps; subst hpath; subst hkey; subst hdata; subst hdirty; subst htrace; subst hslots
  have hcc : (customColor == customColor) = true := beq_self_eq_true customColor
  let actI32 : UInt32 := if isActive then 1 else 0
  let g0 : Compose.GroupEntry (Jvm.JvmVal SelHandleExt) :=
    ⟨[(0, 1614444979)], 1614444979, none,
      .i32 actI32 :: .ext (.modifier []) :: .i64 customColor :: restSlots,
      gdsl, false, gdd, grd, gdr, grc⟩
  let hp0 : SelHandleHeap :=
    ⟨⟨ins, g0 :: restGroups, gs, tco, sc, nsc, false⟩,
      fs, rn, lam, nlam, nis, sk, upd, rc, ra, cd, ts, usr⟩
  let hpMid : SelHandleHeap :=
    ⟨⟨false, g0 :: restGroups,
        [{ path := [(0, 1614444979)], key := 1614444979, kind := .restart, cursor := 3 }],
        1, sc, nsc, false⟩,
      [], [], lam, nlam, nis, false, upd, rc, ra, cd, ts, usr⟩
  let locsMid : Nat → Jvm.JvmVal SelHandleExt :=
    Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
      (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (fun _ => .i32 0)
        0 (.i32 actI32)) 1 (.ext (.modifier []))) 2 (.i64 customColor))
        4 (.ext .composer)) 5 (.i32 0)) 6 (.i32 0))
      4 (.ext .composer)) 7 (.i32 0)) 7 (.i32 2)) 7 (.i32 18)
  have h49 (f : Nat) :
      Jvm.runJvmResFast selHandleHooks (f + 49) SelectionHandleKt_SelectionHandle_prog 0
        SelectionHandleKt_SelectionHandle_prog
        (selHandleInitState isActive customColor 0 (beginRecomposeHeap hp0) jh1) =
      Jvm.runJvmResFast selHandleHooks f SelectionHandleKt_SelectionHandle_prog 58
        (SelectionHandleKt_SelectionHandle_prog.drop 58)
        ⟨58, [.i32 (if !(customColor == customColor) then 1 else 0), .i32 18], locsMid, jh1, hpMid⟩ := by
    cases isActive <;> rfl
  have h49' := h49 411
  rw [hcc] at h49'
  have htailCheck :
      (match Jvm.runJvmResFast selHandleHooks 411 SelectionHandleKt_SelectionHandle_prog 58
          (SelectionHandleKt_SelectionHandle_prog.drop 58)
          ⟨58, [.i32 0, .i32 18], locsMid, jh1, hpMid⟩ with
        | some (r, st) => some (r, st.heap.skipped, st.heap.rootNodes)
        | none => none) = some (.unit, true, []) := by
    cases isActive <;> rfl
  cases htail : Jvm.runJvmResFast selHandleHooks 411 SelectionHandleKt_SelectionHandle_prog 58
      (SelectionHandleKt_SelectionHandle_prog.drop 58)
      ⟨58, [.i32 0, .i32 18], locsMid, jh1, hpMid⟩ with
  | none => rw [htail] at htailCheck; cases htailCheck
  | some p2 =>
    rcases p2 with ⟨r2, st2⟩
    simp only [htail, Option.some.injEq, Prod.mk.injEq] at htailCheck
    rcases htailCheck with ⟨rfl, hsk, hrn⟩
    have hfull : Jvm.runJvmResFast selHandleHooks 460 SelectionHandleKt_SelectionHandle_prog 0
        SelectionHandleKt_SelectionHandle_prog
        (selHandleInitState isActive customColor 0 (beginRecomposeHeap hp0) jh1) =
        some (.unit, st2) := h49'.trans htail
    exact ⟨st2, Jvm.runJvmRes_of_runJvmResFast _ _ _ 0 _ _ _ rfl rfl hfull, hsk, hrn⟩

private theorem selHandle_pass2_skip (isActive : Bool) (customColor : UInt64)
    (hp1 : SelHandleHeap) (jh1 : Jvm.JvmHeap SelHandleExt)
    (g : Compose.GroupEntry (Jvm.JvmVal SelHandleExt))
    (restGroups : List (Compose.GroupEntry (Jvm.JvmVal SelHandleExt)))
    (restSlots : List (Jvm.JvmVal SelHandleExt))
    (hgrps : hp1.composer.groups = g :: restGroups)
    (hpath : g.path = [(0, 1614444979)])
    (hkey : g.key = 1614444979)
    (hdata : g.dataKey? = none)
    (hdirty : g.dirty = false)
    (htrace : hp1.composer.traceEnabled = false)
    (hslots : g.slots = .i32 (if isActive then 1 else 0) :: .ext (.modifier []) :: .i64 customColor :: restSlots) :
    ∃ st2,
      Jvm.runJvmRes selHandleHooks 460 SelectionHandleKt_SelectionHandle_prog
        (selHandleInitState isActive customColor 0 (beginRecomposeHeap hp1) jh1) = some (.unit, st2) ∧
      st2.heap.skipped = true ∧
      st2.heap.rootNodes = [] :=
  selHandle_pass2_skip_case isActive customColor hp1 jh1 g restGroups restSlots hgrps hpath hkey hdata hdirty htrace hslots

/-- UI Theorem 2: Recomposition skipping soundness for `SelectionHandle`. -/
theorem selectionHandle_skipping_soundness (isActive : Bool) (customColor : UInt64) :
    ∃ st1 st2,
      Jvm.runJvmRes selHandleHooks 460 SelectionHandleKt_SelectionHandle_prog
        (selHandleInitState isActive customColor 0) = some (.unit, st1) ∧
      Jvm.runJvmRes selHandleHooks 460 SelectionHandleKt_SelectionHandle_prog
        (selHandleInitState isActive customColor 0 (beginRecomposeHeap st1.heap) st1.jvmHeap) =
        some (.unit, st2) ∧
      st2.heap.skipped = true ∧
      st2.heap.rootNodes = [] := by
  have heval : selHandleCheckPass1 isActive customColor = some (selHandleExpectedPass1 isActive customColor) := by
    cases isActive <;> rfl
  unfold selHandleCheckPass1 selHandleExpectedPass1 at heval
  cases h1 : Jvm.runJvmResFast selHandleHooks 460 SelectionHandleKt_SelectionHandle_prog 0
      SelectionHandleKt_SelectionHandle_prog (selHandleInitState isActive customColor 0) with
  | none => simp [h1] at heval
  | some p1 =>
    rcases p1 with ⟨r1, st1⟩
    cases r1 <;> simp [h1] at heval
    cases hgrps : st1.heap.composer.groups with
    | nil => rw [hgrps] at heval; cases heval
    | cons g restGroups =>
      simp only [hgrps, Option.some.injEq, Prod.mk.injEq] at heval
      rcases heval with ⟨hpath, hkey, hdata, hdirty, htrace, htake⟩
      cases hs0 : g.slots with
      | nil => simp [hs0] at htake
      | cons s0 l1 =>
        cases hs1 : l1 with
        | nil => simp [hs0, hs1] at htake
        | cons s1 l2 =>
          cases hs2 : l2 with
          | nil => simp [hs0, hs1, hs2] at htake
          | cons s2 restSlots =>
            simp only [hs0, hs1, hs2, List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at htake
            rcases htake with ⟨rfl, rfl, rfl⟩
            have hslots : g.slots = .i32 (if isActive then 1 else 0) :: .ext (.modifier []) ::
                .i64 customColor :: restSlots := by
              rw [hs0, hs1, hs2]
            obtain ⟨st2, h2, hsk, hrn⟩ := selHandle_pass2_skip isActive customColor st1.heap st1.jvmHeap
              g restGroups restSlots hgrps hpath hkey hdata hdirty htrace hslots
            exact ⟨st1, st2, Jvm.runJvmRes_of_runJvmResFast _ _ _ 0 _ _ _ rfl rfl h1, h2, hsk, hrn⟩

/-- UI Theorem 3: Both `Dp` `State` delegate lambdas (`lambda$0$0`, `lambda$0$1`) unbox the animated `Dp`,
    and `updateScope` (`lambda$1`) forwards exact parameters + `updateChangedFlags (changed ||| 1)` + `defMask`. -/
theorem selectionHandle_helpers_equiv (d : Float32) (isActive : Bool)
    (color : UInt64) (changed defMask : UInt32) :
    Jvm.runJvm selHandleHooks 20 SelectionHandleKt_SelectionHandle_FNF3uiM_lambda_0_0_prog
      (initComposeState [(0, .ext (.user (.dpState d)))]) = some (.f32 d) ∧
    Jvm.runJvm selHandleHooks 20 SelectionHandleKt_SelectionHandle_FNF3uiM_lambda_0_1_prog
      (initComposeState [(0, .ext (.user (.dpState d)))]) = some (.f32 d) ∧
    (∃ endSt,
      Jvm.runJvmRes selHandleHooks 30 SelectionHandleKt_SelectionHandle_FNF3uiM_lambda_1_prog
        (initComposeState
          [(0, .i32 (if isActive then 1 else 0)), (1, .ext (.modifier [])), (2, .i64 color),
           (4, .i32 changed), (5, .i32 defMask), (6, .ext .composer)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1 ∧
      endSt.heap.recomposeArgs =
        [[.i32 (if isActive then 1 else 0), .ext (.modifier []), .i64 color,
          .ext .composer, .i32 (Compose.updateChangedFlags (changed ||| 1)), .i32 defMask]]) := by
  cases isActive <;> exact ⟨rfl, rfl, ⟨_, rfl, rfl, rfl⟩⟩

/-- UI Theorem 4: `ComposableSingletons$SelectionHandleKt` `<init>`, `<clinit>`, getter, and empty content lambda. -/
theorem selectionHandle_singletons_equiv :
    Jvm.runJvm selHandleBaseHooks 10 ComposableSingletons_SelectionHandleKt_init_prog
      (initComposeState [(0, .ext (.user .singletonsObj))]) = some .unit ∧
    (∃ endSt,
      Jvm.runJvmRes selHandleBaseHooks 30 ComposableSingletons_SelectionHandleKt_clinit_prog
        (initComposeState []) = some (.unit, endSt) ∧
      Jvm.runJvm selHandleBaseHooks 10
        ComposableSingletons_SelectionHandleKt_getLambda__1272467086_ComposeLife_ui_cells_prog
        (initComposeState [(0, .ext (.user .singletonsObj))] default endSt.jvmHeap) =
        some (.ext (.composableLambda 3022500210 selHandleSingletonLamSig 0))) ∧
    (∃ endSt,
      Jvm.runJvmRes selHandleBaseHooks 40
        ComposableSingletons_SelectionHandleKt__get_lambda__1272467086__lambda_0_prog
        (initComposeState [(0, .ext .composer), (1, .i32 0)] selHandleLambdaInitHeap) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = []) :=
  ⟨rfl, ⟨_, rfl, rfl⟩, selHandle_singleton_empty_equiv⟩

end UiCells.KotlinJvmVerification
