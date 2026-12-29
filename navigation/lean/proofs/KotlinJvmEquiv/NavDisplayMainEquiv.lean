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
import Jvm.Tactics
import KotlinJvmBytecode

namespace Navigation.KotlinJvmVerification

open Navigation.KotlinJvmBytecode

set_option maxRecDepth 8000
set_option maxHeartbeats 800000

/-! ### Local JVM Semantics & Hooks for `NavDisplayKt` Main Composables & State (18 methods) -/

/-- Exact AndroidX Compose `RecomposeScopeImplKt.updateChangedFlags(int)` bitmask formula. -/
def ndMainUpdateChangedFlags (flags : UInt32) : UInt32 :=
  let lowMask : UInt32 := 0x12492492
  let highMask : UInt32 := 0x24924924
  let lowBits := flags &&& lowMask
  let highBits := flags &&& highMask
  (flags &&& (~~~(lowMask ||| highMask))) ||| lowBits ||| (highBits >>> 1) ||| ((lowBits <<< 1) &&& highBits)

/-- Domain extension values for `rememberNavDisplayState`, `CrossfadePredictiveNavDisplay`,
    `MaterialPredictiveNavDisplay`, and their lambdas. -/
inductive NdMainExt where
  | unitObj
  | composer
  | composerCompanion
  | composerEmpty
  | scopeUpdateScope (groupKey : UInt32)
  | alignmentCompanion
  | alignment (id : Nat)
  | modifierCompanion
  | modifier (id : Nat)
  | animSpec (id : Nat)
  | boxScopeInstance
  | composeUiNodeCompanion
  | uiNodeFn (tag : String)
  | applier
  | compLocalMap
  | measurePolicy
  | localExcludedEntries
  | providedValue (v : Jvm.JvmVal NdMainExt)
  | navEntry (contentKey : Nat)
  | scene (clsTag : String) (key : Nat) (entries : List Nat)
  | overlayScene (clsTag : String) (key : Nat) (entries : List Nat)
  | sceneState (cur : NdMainExt) (prev : List NdMainExt) (overlays : List NdMainExt)
  | navIdle
  | navInProgress (id : Nat) (progress : Float32)
  | navEvent (progress : Float32)
  | kClass (clsTag : String)
  | valList (xs : List (Jvm.JvmVal NdMainExt))
  | valSet (xs : List (Jvm.JvmVal NdMainExt))
  | valMap (entries : List (Jvm.JvmVal NdMainExt × Jvm.JvmVal NdMainExt))
  | mapEntry (k v : Jvm.JvmVal NdMainExt)
  | stateSetRef (id : Nat)
  | mutSetRef (id : Nat)
  | stateMapRef (id : Nat)
  | mutMapRef (id : Nat)
  | iterRef (id : Nat)
  | animatedContentState (label : String) (targetStateRef : Jvm.JvmVal NdMainExt) (activeKeys : List (Jvm.JvmVal NdMainExt))
  | sceneContentFn (key : Nat)
  | lambdaObj (tag : String) (captures : List (Jvm.JvmVal NdMainExt))
  deriving Inhabited

abbrev NdMainVal := Jvm.JvmVal NdMainExt

/-- Recorded invocation of `AnimatedContentKt.AnimatedContent`. -/
structure NdAnimatedContentCall where
  label : String
  targetStateRef : NdMainVal
  activeKeys : List NdMainVal
  hasTransitionSpec : Bool
  hasComparator : Bool
  deriving Inhabited

/-- Recorded recomposition call forwarded from `CrossfadePredictiveNavDisplay$lambda$1` or
    `MaterialPredictiveNavDisplay$lambda$1`. -/
structure NdRecomposeCall where
  target : String
  sceneState : NdMainVal
  transitionState : NdMainVal
  modifier : NdMainVal
  alignment : NdMainVal
  animSpec : NdMainVal
  animateInternal : UInt32
  clipUsingWindowShape : Option UInt32
  changed : UInt32
  defaultMask : UInt32
  deriving Inhabited

/-- Heap and Composer audit state for `NavDisplayKt` main composables. -/
structure NdMainHeap where
  shouldExecute : Bool := true
  returnRestartScope : Bool := true
  composerChanged : Bool := false
  composerInserting : Bool := true
  skippedToGroupEnd : Bool := false
  startedRestartGroups : List UInt32 := []
  registeredScopeLambda : Option NdMainVal := none
  stateSets : Array (List NdMainVal) := #[]
  mutSets : Array (List NdMainVal) := #[]
  stateMaps : Array (List (NdMainVal × NdMainVal)) := #[]
  mutMaps : Array (List (NdMainVal × NdMainVal)) := #[]
  iters : Array (List NdMainVal) := #[]
  animatedContentCalls : List NdAnimatedContentCall := []
  disposableEffectCount : Nat := 0
  providedExcluded : List NdMainVal := []
  invokedSceneContents : List Nat := []
  recomposeCalls : List NdRecomposeCall := []
  deriving Inhabited

abbrev NdMainState := Jvm.JvmState NdMainExt NdMainHeap

private def ndMainInitState (slots : List (Nat × NdMainVal))
    (hp : NdMainHeap := {}) (jh : Jvm.JvmHeap NdMainExt := {}) : NdMainState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private def ndMainBeqExt : NdMainExt → NdMainExt → Bool
  | .unitObj, .unitObj => true
  | .composerEmpty, .composerEmpty => true
  | .navIdle, .navIdle => true
  | .navInProgress id1 _, .navInProgress id2 _ => id1 == id2
  | .kClass a, .kClass b => a == b
  | .scene c1 k1 e1, .scene c2 k2 e2 => c1 == c2 && k1 == k2 && e1 == e2
  | .overlayScene c1 k1 e1, .overlayScene c2 k2 e2 => c1 == c2 && k1 == k2 && e1 == e2
  | .navEntry a, .navEntry b => a == b
  | _, _ => false

private def ndMainBeqVal : NdMainVal → NdMainVal → Bool
  | .ext (.valList xs), .ext (.valList ys) =>
    xs.length == ys.length && (xs.zip ys).all fun (a, b) => Jvm.JvmVal.beqVal ndMainBeqExt a b
  | .ext (.valSet xs), .ext (.valSet ys) =>
    xs.length == ys.length && (xs.zip ys).all fun (a, b) => Jvm.JvmVal.beqVal ndMainBeqExt a b
  | a, b => Jvm.JvmVal.beqVal ndMainBeqExt a b

private def ndMainBeqRefExt : NdMainExt → NdMainExt → Option Bool
  | .composerEmpty, .composerEmpty => some true
  | .composerEmpty, _ | _, .composerEmpty => some false
  | .unitObj, .unitObj => some true
  | .navIdle, .navIdle => some true
  | _, _ => none

private def ndDedup (xs : List NdMainVal) : List NdMainVal :=
  xs.foldl (fun acc x => if acc.any (ndMainBeqVal · x) then acc else acc ++ [x]) []

private def ndSetRemoveAll (xs ys : List NdMainVal) : List NdMainVal :=
  xs.filter fun x => !(ys.any (ndMainBeqVal · x))

private def ndSetAddAll (xs ys : List NdMainVal) : List NdMainVal :=
  ys.foldl (fun acc y => if acc.any (ndMainBeqVal · y) then acc else acc ++ [y]) xs

private def ndMapLookup (m : List (NdMainVal × NdMainVal)) (k : NdMainVal) : Option NdMainVal :=
  (m.find? fun (k', _) => ndMainBeqVal k' k).map Prod.snd

private def ndMapPut (m : List (NdMainVal × NdMainVal)) (k v : NdMainVal) : List (NdMainVal × NdMainVal) :=
  (m.filter fun (k', _) => !ndMainBeqVal k' k) ++ [(k, v)]

private def ndMapRemove (m : List (NdMainVal × NdMainVal)) (k : NdMainVal) : List (NdMainVal × NdMainVal) :=
  m.filter fun (k', _) => !ndMainBeqVal k' k

private def ndMapPutAll (dst src : List (NdMainVal × NdMainVal)) : List (NdMainVal × NdMainVal) :=
  src.foldl (fun acc (k, v) => ndMapPut acc k v) dst

private def ndSceneKeyVal : NdMainVal → Option NdMainVal
  | .ext (.scene c k _) => some (.pair (.ext (.kClass c)) (.boxedInt (UInt32.ofNat k)))
  | .ext (.overlayScene c k _) => some (.pair (.ext (.kClass c)) (.boxedInt (UInt32.ofNat k)))
  | _ => none

private def ndReadCollection? (hp : NdMainHeap) (jh : Jvm.JvmHeap NdMainExt) : NdMainVal → Option (List NdMainVal)
  | .ext (.valList xs) => some xs
  | .ext (.valSet xs) => some xs
  | .ext (.stateSetRef id) => hp.stateSets[id]?
  | .ext (.mutSetRef id) => hp.mutSets[id]?
  | .heapRef addr =>
    match jh.readField? (.heapRef addr) "elems" with
    | some (.ext (.valList xs)) => some xs
    | _ =>
      match jh.readField? (.heapRef addr) "arr" with
      | some (.heapRef arrAddr) =>
        match jh.get? arrAddr with
        | some (.objArray _ elems) => some elems.toList
        | _ => none
      | _ =>
        match jh.readField? (.heapRef addr) "setId" with
        | some (.i32 id) => hp.mutSets[id.toNat]?
        | _ => none
  | _ => none

private def ndReadMap? (hp : NdMainHeap) (jh : Jvm.JvmHeap NdMainExt) :
    NdMainVal → Option (List (NdMainVal × NdMainVal))
  | .ext (.valMap entries) => some entries
  | .ext (.stateMapRef id) => hp.stateMaps[id]?
  | .ext (.mutMapRef id) => hp.mutMaps[id]?
  | .heapRef addr =>
    match jh.readField? (.heapRef addr) "mapId" with
    | some (.i32 id) => hp.mutMaps[id.toNat]?
    | _ => none
  | _ => none

private def ndMainIsSubtypeOf (subCls supCls : String) : Bool :=
  subCls == supCls ||
  supCls == "java/lang/Object" ||
  supCls == "java/lang/Iterable" ||
  supCls == "java/util/Collection" ||
  supCls == "java/util/List" ||
  supCls == "java/util/Set" ||
  supCls == "java/util/Map" ||
  supCls == "java/util/Comparator" ||
  supCls == "androidx/compose/runtime/DisposableEffectResult" ||
  supCls == "com/alexvanyo/composelife/navigation/NavDisplayState" ||
  supCls == "com/alexvanyo/composelife/ui/util/TargetState" ||
  Jvm.defaultIsSubtypeOf subCls supCls

private def ndMainCheckInstanceOf (cls : String) (v : NdMainVal) : Bool :=
  match v with
  | .ext .navIdle =>
    cls == "androidx/navigationevent/NavigationEventTransitionState$Idle" ||
    cls == "androidx/navigationevent/NavigationEventTransitionState" || cls == "java/lang/Object"
  | .ext (.navInProgress _ _) =>
    cls == "androidx/navigationevent/NavigationEventTransitionState$InProgress" ||
    cls == "androidx/navigationevent/NavigationEventTransitionState" || cls == "java/lang/Object"
  | .ext .applier => cls == "androidx/compose/runtime/Applier" || cls == "java/lang/Object"
  | .ext _ => cls == "java/lang/Object"
  | _ => Jvm.defaultCheckInstanceOf (fun _ _ => false) cls v

private def ndMainCheckCast (cls : String) (v : NdMainVal) : Option NdMainVal :=
  match v with
  | .null => some .null
  | .heapRef _ | .ext _ | .boxedInt _ | .pair _ _ => some v
  | _ => Jvm.defaultCheckCast (fun _ _ => none) cls v

private def ndMainMkHooks
    (runInvokeStatic : NdMainState → String → String → String →
      Option (Option NdMainState ⊕ Option NdMainVal) := fun _ _ _ _ => none)
    (runInvokeSpecial : NdMainState → String → String → String →
      Option (Option NdMainState ⊕ Option NdMainVal) := fun _ _ _ _ => none)
    (runInvokeInterface : NdMainState → String → String → String →
      Option (Option NdMainState ⊕ Option NdMainVal) := fun _ _ _ _ => none) :
    Jvm.JvmHooks NdMainExt NdMainHeap where
  beqExt := ndMainBeqExt
  beqRefExt := ndMainBeqRefExt
  extDisjointFromHeap := fun e => match e with | .composerEmpty => true | _ => false
  isSubtypeOf := ndMainIsSubtypeOf
  iteZero? v jump fall :=
    match v.asI32?.map (· == 0) with | some true => jump | some false => fall | none => none
  iteNonZero? v jump fall :=
    match v.asI32?.map (· == 0) with | some true => fall | some false => jump | none => none
  checkInstanceOf := ndMainCheckInstanceOf
  checkCast := ndMainCheckCast
  resolveStatic st cls field _desc :=
    match field, cls with
    | "INSTANCE", "kotlin/Unit" => some (.ext .unitObj)
    | "INSTANCE", "androidx/navigationevent/NavigationEventTransitionState$Idle" => some (.ext .navIdle)
    | "INSTANCE", "androidx/compose/foundation/layout/BoxScopeInstance" => some (.ext .boxScopeInstance)
    | "Companion", "androidx/compose/runtime/Composer" => some (.ext .composerCompanion)
    | "Companion", "androidx/compose/ui/Alignment" => some (.ext .alignmentCompanion)
    | "Companion", "androidx/compose/ui/Modifier" => some (.ext .modifierCompanion)
    | "Companion", "androidx/compose/ui/node/ComposeUiNode" => some (.ext .composeUiNodeCompanion)
    | _, _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.alloc (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeDynamic st bsmKind _bsmArg desc :=
    if bsmKind != "LambdaMetafactory" then .inr none
    else if desc == "()Lkotlin/jvm/functions/Function1;" then
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lambdaObj "fn1_0" []) :: st.stack })
    else if desc == "(Z)Lkotlin/jvm/functions/Function4;" then
      match st.stack with
      | .i32 clipW :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.lambdaObj "matTrans" [.i32 clipW]) :: rest })
      | _ => .inr none
    else if desc == "(Ljava/util/Set;)Lkotlin/jvm/functions/Function1;" then
      match st.stack with
      | s :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.lambdaObj "notInSet" [s]) :: rest })
      | _ => .inr none
    else if desc == "(Ljava/util/Set;Landroidx/compose/runtime/snapshots/SnapshotStateSet;)Lkotlin/jvm/functions/Function1;" then
      match st.stack with
      | s2 :: s1 :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.lambdaObj "disp8" [s1, s2]) :: rest })
      | _ => .inr none
    else if desc == "(Landroidx/compose/runtime/snapshots/SnapshotStateSet;Landroidx/compose/runtime/snapshots/SnapshotStateMap;Ljava/util/Set;)Lkotlin/jvm/functions/Function1;" then
      match st.stack with
      | s3 :: s2 :: s1 :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.lambdaObj "disp9" [s1, s2, s3]) :: rest })
      | _ => .inr none
    else if desc == "(Lcom/alexvanyo/composelife/navigation/NavDisplayState;)Lkotlin/jvm/functions/Function3;" then
      match st.stack with
      | nds :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.lambdaObj "sceneContent" [nds]) :: rest })
      | _ => .inr none
    else if desc == "(Landroidx/navigation3/scene/Scene;)Lkotlin/jvm/functions/Function2;" ||
            desc == "(Landroidx/navigation3/scene/OverlayScene;)Lkotlin/jvm/functions/Function2;" then
      match st.stack with
      | sc :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.lambdaObj "innerSceneContent" [sc]) :: rest })
      | _ => .inr none
    else
      match st.stack with
      | .i32 defM :: .i32 ch :: .i32 clipW :: .i32 anim :: spec :: align :: mod :: navTr :: scSt :: rest =>
        let lam := .ext (.lambdaObj "matRecompose" [scSt, navTr, mod, align, spec, .i32 anim, .i32 clipW, .i32 ch, .i32 defM])
        .inl (some { st with pc := st.pc + 1, stack := lam :: rest })
      | .i32 defM :: .i32 ch :: .i32 anim :: spec :: align :: mod :: navTr :: scSt :: rest =>
        let lam := .ext (.lambdaObj "xfadeRecompose" [scSt, navTr, mod, align, spec, .i32 anim, .i32 ch, .i32 defM])
        .inl (some { st with pc := st.pc + 1, stack := lam :: rest })
      | _ => .inr none
  stepInvokeSpecial st cls method desc :=
    match runInvokeSpecial st cls method desc with
    | some r => r
    | none =>
      match cls, method, st.stack with
      | "java/lang/Object", "<init>", .heapRef _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "java/util/ArrayList", "<init>", .i32 _ :: .heapRef addr :: rest =>
        let jh' := st.jvmHeap.writeField addr "elems" (.ext (.valList []))
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
      | "java/util/LinkedHashMap", "<init>", .i32 _ :: .heapRef addr :: rest =>
        let id := st.heap.mutMaps.size
        let hp' := { st.heap with mutMaps := st.heap.mutMaps.push [] }
        let jh' := st.jvmHeap.writeField addr "mapId" (.i32 (UInt32.ofNat id))
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp', jvmHeap := jh' })
      | "java/util/LinkedHashSet", "<init>", .heapRef addr :: rest =>
        let id := st.heap.mutSets.size
        let hp' := { st.heap with mutSets := st.heap.mutSets.push [] }
        let jh' := st.jvmHeap.writeField addr "setId" (.i32 (UInt32.ofNat id))
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp', jvmHeap := jh' })
      | "com/alexvanyo/composelife/ui/util/TargetState$Single", "<init>", cur :: .heapRef addr :: rest =>
        let jh' := st.jvmHeap.writeField addr "current" cur
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
      | "com/alexvanyo/composelife/ui/util/TargetState$InProgress", "<init>",
          metaVal :: .f32 prog :: prov :: cur :: .heapRef addr :: rest =>
        let jh1 := st.jvmHeap.writeField addr "current" cur
        let jh2 := jh1.writeField addr "provisional" prov
        let jh3 := jh2.writeField addr "progress" (.f32 prog)
        let jh4 := jh3.writeField addr "metadata" metaVal
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh4 })
      | _, _, _ => .inr none
  stepInvokeVirtual st _cls method _desc :=
    match method, st.stack with
    | "getEmpty", .ext .composerCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
    | "getTopStart", .ext .alignmentCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.alignment 0) :: rest })
    | "getConstructor", .ext .composeUiNodeCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uiNodeFn "ctor") :: rest })
    | "getSetMeasurePolicy", .ext .composeUiNodeCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uiNodeFn "measure") :: rest })
    | "getSetResolvedCompositionLocals", .ext .composeUiNodeCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uiNodeFn "locals") :: rest })
    | "getApplyOnDeactivatedNodeAssertion", .ext .composeUiNodeCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uiNodeFn "deact") :: rest })
    | "getSetCompositeKeyHash", .ext .composeUiNodeCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uiNodeFn "hash") :: rest })
    | "getSetModifier", .ext .composeUiNodeCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uiNodeFn "mod") :: rest })
    | "getCurrentScene", .ext (.sceneState cur _ _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext cur :: rest })
    | "getPreviousScenes", .ext (.sceneState _ prev _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.valList (prev.map .ext)) :: rest })
    | "getOverlayScenes", .ext (.sceneState _ _ ovs) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.valList (ovs.map .ext)) :: rest })
    | "getLatestEvent", .ext (.navInProgress _ p) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.navEvent p) :: rest })
    | "getProgress", .ext (.navEvent p) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f32 p :: rest })
    | "getCurrent", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "current" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getProvisional", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "provisional" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getClass", .ext (.scene c _ _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .classRef c :: rest })
    | "getClass", .ext (.overlayScene c _ _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .classRef c :: rest })
    | "getContentKey", .ext (.navEntry k) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .boxedInt (UInt32.ofNat k) :: rest })
    | "provides", v :: .ext .localExcludedEntries :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.providedValue v) :: rest })
    | "clear", .ext (.stateSetRef id) :: rest =>
      if h : id < st.heap.stateSets.size then
        let hp' := { st.heap with stateSets := st.heap.stateSets.set id [] h }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      else .inr none
    | "addAll", col :: .ext (.stateSetRef id) :: rest =>
      if h : id < st.heap.stateSets.size then
        match ndReadCollection? st.heap st.jvmHeap col with
        | some ys =>
          let xs' := ndSetAddAll st.heap.stateSets[id] ys
          let hp' := { st.heap with stateSets := st.heap.stateSets.set id xs' h }
          .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest, heap := hp' })
        | none => .inr none
      else .inr none
    | "putAll", mVal :: .ext (.stateMapRef id) :: rest =>
      if h : id < st.heap.stateMaps.size then
        match ndReadMap? st.heap st.jvmHeap mVal with
        | some src =>
          let m' := ndMapPutAll st.heap.stateMaps[id] src
          let hp' := { st.heap with stateMaps := st.heap.stateMaps.set id m' h }
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
        | none => .inr none
      else .inr none
    | "keySet", .ext (.stateMapRef id) :: rest =>
      match st.heap.stateMaps[id]? with
      | some entries =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.valSet (entries.map Prod.fst)) :: rest })
      | none => .inr none
    | "remove", k :: .ext (.stateMapRef id) :: rest =>
      if h : id < st.heap.stateMaps.size then
        let old := st.heap.stateMaps[id]
        let prev := (ndMapLookup old k).getD .null
        let hp' := { st.heap with stateMaps := st.heap.stateMaps.set id (ndMapRemove old k) h }
        .inl (some { st with pc := st.pc + 1, stack := prev :: rest, heap := hp' })
      else .inr none
    | _, _ => .inr none
  stepInvokeInterface st cls method desc :=
    match runInvokeInterface st cls method desc with
    | some r => r
    | none =>
      match method, st.stack with
      | "startRestartGroup", .i32 gk :: .ext .composer :: rest =>
        let hp' := { st.heap with startedRestartGroups := st.heap.startedRestartGroups ++ [gk] }
        .inl (some { st with pc := st.pc + 1, stack := .ext .composer :: rest, heap := hp' })
      | "endRestartGroup", .ext .composer :: rest =>
        let sv : NdMainVal :=
          if st.heap.returnRestartScope then
            .ext (.scopeUpdateScope (st.heap.startedRestartGroups.getLast?.getD 0))
          else .null
        .inl (some { st with pc := st.pc + 1, stack := sv :: rest })
      | "updateScope", lam :: .ext (.scopeUpdateScope _) :: rest =>
        let hp' := { st.heap with registeredScopeLambda := some lam }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | "startReplaceGroup", _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "endReplaceGroup", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "changed", _ :: .ext .composer :: rest
      | "changedInstance", _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.composerChanged then 1 else 0) :: rest })
      | "shouldExecute", _ :: _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.shouldExecute then 1 else 0) :: rest })
      | "skipToGroupEnd", .ext .composer :: rest =>
        let hp' := { st.heap with skippedToGroupEnd := true }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | "rememberedValue", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
      | "updateRememberedValue", _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "getApplier", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .applier :: rest })
      | "getCurrentCompositionLocalMap", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .compLocalMap :: rest })
      | "getInserting", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.composerInserting then 1 else 0) :: rest })
      | "startReusableNode", .ext .composer :: rest
      | "useNode", .ext .composer :: rest
      | "endNode", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "createNode", _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "getKey", .ext (.scene _ k _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .boxedInt (UInt32.ofNat k) :: rest })
      | "getKey", .ext (.overlayScene _ k _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .boxedInt (UInt32.ofNat k) :: rest })
      | "getKey", .ext (.mapEntry k _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := k :: rest })
      | "getValue", .ext (.mapEntry _ v) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | "getEntries", .ext (.scene _ _ es) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.valList (es.map (.ext ∘ .navEntry))) :: rest })
      | "getEntries", .ext (.overlayScene _ _ es) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.valList (es.map (.ext ∘ .navEntry))) :: rest })
      | "getContent", .ext (.scene _ k _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.sceneContentFn k) :: rest })
      | "getContent", .ext (.overlayScene _ k _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.sceneContentFn k) :: rest })
      | "getCurrentTargetsInTransition", .ext (.animatedContentState _ _ keys) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.valMap (keys.map (·, .ext .unitObj))) :: rest })
      | "invoke", _ :: _ :: .ext (.sceneContentFn k) :: rest =>
        let hp' := { st.heap with invokedSceneContents := st.heap.invokedSceneContents ++ [k] }
        .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest, heap := hp' })
      | "contains", x :: setVal :: rest =>
        match ndReadCollection? st.heap st.jvmHeap setVal with
        | some xs =>
          let found := xs.any (ndMainBeqVal · x)
          .inl (some { st with pc := st.pc + 1, stack := .i32 (if found then 1 else 0) :: rest })
        | none => .inr none
      | "removeAll", col :: .ext (.mutSetRef id) :: rest =>
        if h : id < st.heap.mutSets.size then
          match ndReadCollection? st.heap st.jvmHeap col with
          | some ys =>
            let xs' := ndSetRemoveAll st.heap.mutSets[id] ys
            let hp' := { st.heap with mutSets := st.heap.mutSets.set id xs' h }
            .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest, heap := hp' })
          | none => .inr none
        else .inr none
      | "addAll", col :: .ext (.mutSetRef id) :: rest =>
        if h : id < st.heap.mutSets.size then
          match ndReadCollection? st.heap st.jvmHeap col with
          | some ys =>
            let xs' := ndSetAddAll st.heap.mutSets[id] ys
            let hp' := { st.heap with mutSets := st.heap.mutSets.set id xs' h }
            .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest, heap := hp' })
          | none => .inr none
        else .inr none
      | "addAll", col :: .heapRef addr :: rest =>
        match st.jvmHeap.readField? (.heapRef addr) "setId" with
        | some (.i32 id) =>
          if h : id.toNat < st.heap.mutSets.size then
            match ndReadCollection? st.heap st.jvmHeap col with
            | some ys =>
              let xs' := ndSetAddAll st.heap.mutSets[id.toNat] ys
              let hp' := { st.heap with mutSets := st.heap.mutSets.set id.toNat xs' h }
              .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest, heap := hp' })
            | none => .inr none
          else .inr none
        | _ => .inr none
      | "add", elem :: .heapRef addr :: rest =>
        match st.jvmHeap.readField? (.heapRef addr) "elems" with
        | some (.ext (.valList xs)) =>
          let jh' := st.jvmHeap.writeField addr "elems" (.ext (.valList (xs ++ [elem])))
          .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest, jvmHeap := jh' })
        | _ => .inr none
      | "size", mVal :: rest =>
        match ndReadMap? st.heap st.jvmHeap mVal with
        | some entries =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat entries.length) :: rest })
        | none => .inr none
      | "keySet", mVal :: rest =>
        match ndReadMap? st.heap st.jvmHeap mVal with
        | some entries =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.valSet (entries.map Prod.fst)) :: rest })
        | none => .inr none
      | "entrySet", mVal :: rest =>
        match ndReadMap? st.heap st.jvmHeap mVal with
        | some entries =>
          let es := entries.map fun (k, v) => .ext (.mapEntry k v)
          .inl (some { st with pc := st.pc + 1, stack := .ext (.valSet es) :: rest })
        | none => .inr none
      | "put", v :: k :: mVal :: rest =>
        let mapId? : Option Nat :=
          match mVal with
          | .ext (.mutMapRef id) => some id
          | .heapRef addr =>
            match st.jvmHeap.readField? (.heapRef addr) "mapId" with
            | some (.i32 id) => some id.toNat
            | _ => none
          | _ => none
        match mapId? with
        | some id =>
          if h : id < st.heap.mutMaps.size then
            let old := st.heap.mutMaps[id]
            let prev := (ndMapLookup old k).getD .null
            let hp' := { st.heap with mutMaps := st.heap.mutMaps.set id (ndMapPut old k v) h }
            .inl (some { st with pc := st.pc + 1, stack := prev :: rest, heap := hp' })
          else .inr none
        | none => .inr none
      | "iterator", col :: rest =>
        match ndReadCollection? st.heap st.jvmHeap col with
        | some xs =>
          let id := st.heap.iters.size
          let hp' := { st.heap with iters := st.heap.iters.push xs }
          .inl (some { st with pc := st.pc + 1, stack := .ext (.iterRef id) :: rest, heap := hp' })
        | none => .inr none
      | "hasNext", .ext (.iterRef id) :: rest =>
        match st.heap.iters[id]? with
        | some xs =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (if xs.isEmpty then 0 else 1) :: rest })
        | none => .inr none
      | "next", .ext (.iterRef id) :: rest =>
        if h : id < st.heap.iters.size then
          match st.heap.iters[id] with
          | x :: tl =>
            let hp' := { st.heap with iters := st.heap.iters.set id tl h }
            .inl (some { st with pc := st.pc + 1, stack := x :: rest, heap := hp' })
          | [] => .inr none
        else .inr none
      | _, _ => .inr none
  stepInvokeStatic st cls method desc :=
    if method == "updateChangedFlags" then
      match st.stack with
      | .i32 flags :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (ndMainUpdateChangedFlags flags) :: rest })
      | _ => .inr none
    else match Jvm.composeStdStaticStep st method with
    | some r => r
    | none =>
      match runInvokeStatic st cls method desc with
      | some r => r
      | none =>
        match method, st.stack with
        | "checkNotNullParameter", .str _ :: obj :: rest =>
          match obj with | .null => .inr none | _ => .inl (some { st with pc := st.pc + 1, stack := rest })
        | "areEqual", b :: a :: rest =>
          let eq := ndMainBeqVal a b
          .inl (some { st with pc := st.pc + 1, stack := .i32 (if eq then 1 else 0) :: rest })
        | "getOrCreateKotlinClass", .classRef c :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.kClass c) :: rest })
        | "to", b :: a :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .pair a b :: rest })
        | "getLocalEntriesToExcludeFromCurrentScene", rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .localExcludedEntries :: rest })
        | "rememberComposableLambda", .i32 _ :: .ext .composer :: blk :: .i32 _ :: .i32 _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := blk :: rest })
        | "CompositionLocalProvider", .i32 _ :: .ext .composer :: _content :: .ext (.providedValue pv) :: rest =>
          let hp' := { st.heap with providedExcluded := st.heap.providedExcluded ++ [pv] }
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
        | "maybeCachedBoxMeasurePolicy", .i32 _ :: .ext (.alignment _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .measurePolicy :: rest })
        | "spring$default", _ :: .i32 _ :: _ :: .f32 _ :: .f32 _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.animSpec 0) :: rest })
        | "mutableStateSetOf", rest =>
          let id := st.heap.stateSets.size
          let hp' := { st.heap with stateSets := st.heap.stateSets.push [] }
          .inl (some { st with pc := st.pc + 1, stack := .ext (.stateSetRef id) :: rest, heap := hp' })
        | "mutableStateMapOf", rest =>
          let id := st.heap.stateMaps.size
          let hp' := { st.heap with stateMaps := st.heap.stateMaps.push [] }
          .inl (some { st with pc := st.pc + 1, stack := .ext (.stateMapRef id) :: rest, heap := hp' })
        | "createMapBuilder", rest =>
          let id := st.heap.mutMaps.size
          let hp' := { st.heap with mutMaps := st.heap.mutMaps.push [] }
          .inl (some { st with pc := st.pc + 1, stack := .ext (.mutMapRef id) :: rest, heap := hp' })
        | "build", mVal :: rest =>
          match ndReadMap? st.heap st.jvmHeap mVal with
          | some entries => .inl (some { st with pc := st.pc + 1, stack := .ext (.valMap entries) :: rest })
          | none => .inr none
        | "getValue", k :: mVal :: rest =>
          match ndReadMap? st.heap st.jvmHeap mVal with
          | some entries =>
            match ndMapLookup entries k with
            | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
            | none => .inr none
          | none => .inr none
        | "lastOrNull", col :: rest =>
          match ndReadCollection? st.heap st.jvmHeap col with
          | some xs => .inl (some { st with pc := st.pc + 1, stack := xs.getLast?.getD .null :: rest })
          | none => .inr none
        | "getLastIndex", col :: rest =>
          match ndReadCollection? st.heap st.jvmHeap col with
          | some xs =>
            let idx : UInt32 := if xs.isEmpty then 0xFFFFFFFF else UInt32.ofNat (xs.length - 1)
            .inl (some { st with pc := st.pc + 1, stack := .i32 idx :: rest })
          | none => .inr none
        | "getOrNull", .i32 idx :: col :: rest =>
          match ndReadCollection? st.heap st.jvmHeap col with
          | some xs =>
            let v := if idx.toBitVec.slt 0#32 then .null else xs[idx.toNat]?.getD .null
            .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | "listOf", x :: rest =>
          if desc == "([Ljava/lang/Object;)Ljava/util/List;" then
            match x with
            | .heapRef addr =>
              match st.jvmHeap.get? addr with
              | some (.objArray _ elems) =>
                .inl (some { st with pc := st.pc + 1, stack := .ext (.valList elems.toList) :: rest })
              | _ => .inr none
            | _ => .inr none
          else
            .inl (some { st with pc := st.pc + 1, stack := .ext (.valList [x]) :: rest })
        | "listOfNotNull", x :: rest =>
          if desc == "([Ljava/lang/Object;)Ljava/util/List;" then
            match x with
            | .heapRef addr =>
              match st.jvmHeap.get? addr with
              | some (.objArray _ elems) =>
                let nonNulls := elems.toList.filter fun e => match e with | .null => false | _ => true
                .inl (some { st with pc := st.pc + 1, stack := .ext (.valList nonNulls) :: rest })
              | _ => .inr none
            | _ => .inr none
          else
            let out := match x with | .null => [] | _ => [x]
            .inl (some { st with pc := st.pc + 1, stack := .ext (.valList out) :: rest })
        | "plus", rhs :: lhs :: rest =>
          match ndReadCollection? st.heap st.jvmHeap lhs, ndReadCollection? st.heap st.jvmHeap rhs with
          | some xs, some ys =>
            let res : NdMainVal :=
              if cls == "kotlin/collections/SetsKt" then .ext (.valSet (ndSetAddAll xs ys))
              else .ext (.valList (xs ++ ys))
            .inl (some { st with pc := st.pc + 1, stack := res :: rest })
          | _, _ => .inr none
        | "reversed", col :: rest =>
          match ndReadCollection? st.heap st.jvmHeap col with
          | some xs => .inl (some { st with pc := st.pc + 1, stack := .ext (.valList xs.reverse) :: rest })
          | none => .inr none
        | "toList", col :: rest =>
          match ndReadCollection? st.heap st.jvmHeap col with
          | some xs => .inl (some { st with pc := st.pc + 1, stack := .ext (.valList xs) :: rest })
          | none => .inr none
        | "toSet", col :: rest =>
          match ndReadCollection? st.heap st.jvmHeap col with
          | some xs => .inl (some { st with pc := st.pc + 1, stack := .ext (.valSet (ndDedup xs)) :: rest })
          | none => .inr none
        | "toMutableSet", col :: rest =>
          match ndReadCollection? st.heap st.jvmHeap col with
          | some xs =>
            let id := st.heap.mutSets.size
            let hp' := { st.heap with mutSets := st.heap.mutSets.push (ndDedup xs) }
            .inl (some { st with pc := st.pc + 1, stack := .ext (.mutSetRef id) :: rest, heap := hp' })
          | none => .inr none
        | "collectionSizeOrDefault", .i32 _ :: col :: rest =>
          match ndReadCollection? st.heap st.jvmHeap col with
          | some xs => .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat xs.length) :: rest })
          | none => .inr none
        | "mapCapacity", .i32 n :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 n :: rest })
        | "coerceAtLeast", .i32 b :: .i32 a :: rest =>
          let r := if a.toBitVec.slt b.toBitVec then b else a
          .inl (some { st with pc := st.pc + 1, stack := .i32 r :: rest })
        | "DisposableEffect", _ :: .ext .composer :: _ :: _ :: _ :: rest =>
          if desc == "(Ljava/lang/Object;Ljava/lang/Object;Lkotlin/jvm/functions/Function1;Landroidx/compose/runtime/Composer;I)V" then
            let hp' := { st.heap with disposableEffectCount := st.heap.disposableEffectCount + 1 }
            .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
          else .inr none
        | "DisposableEffect", _ :: .ext .composer :: _ :: _ :: rest =>
          let hp' := { st.heap with disposableEffectCount := st.heap.disposableEffectCount + 1 }
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
        | "rememberAnimatedContentState",
            .i32 _ :: .i32 _ :: .ext .composer :: .str lbl :: _keyFn :: tsVal :: rest =>
          let activeKeys : List NdMainVal :=
            match tsVal with
            | .heapRef addr =>
              match st.jvmHeap.readField? (.heapRef addr) "current",
                    st.jvmHeap.readField? (.heapRef addr) "provisional" with
              | some cur, some prov =>
                [ndSceneKeyVal cur, ndSceneKeyVal prov].filterMap id
              | some cur, none =>
                [ndSceneKeyVal cur].filterMap id
              | _, _ => []
            | _ => []
          let acs : NdMainVal := .ext (.animatedContentState lbl tsVal activeKeys)
          .inl (some { st with pc := st.pc + 1, stack := acs :: rest })
        | "AnimatedContent",
            .i32 _ :: .i32 _ :: .ext .composer :: _content :: .i32 _ :: _spec :: cmp :: tspec :: _align :: _mod ::
              .ext (.animatedContentState lbl tsVal keys) :: rest =>
          let call : NdAnimatedContentCall := {
            label := lbl
            targetStateRef := tsVal
            activeKeys := keys
            hasTransitionSpec := match tspec with | .null => false | _ => true
            hasComparator := match cmp with | .null => false | _ => true
          }
          let hp' := { st.heap with animatedContentCalls := st.heap.animatedContentCalls ++ [call] }
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
        | _, _ => .inr none

private def ndMainBaseHooks : Jvm.JvmHooks NdMainExt NdMainHeap := ndMainMkHooks

private def ndMainSubVoid (hooks : Jvm.JvmHooks NdMainExt NdMainHeap) (prog : List Jvm.JvmInstr)
    (st : NdMainState) (args : List (Nat × NdMainVal)) (rest : List NdMainVal) (fuel : Nat := 40) :
    Option (Option NdMainState ⊕ Option NdMainVal) :=
  match Jvm.runJvmResFast hooks fuel prog 0 prog (ndMainInitState args st.heap st.jvmHeap) with
  | some (.unit, endSt) =>
    some (.inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap }))
  | _ => some (.inr none)

private def ndMainSubRet (hooks : Jvm.JvmHooks NdMainExt NdMainHeap) (prog : List Jvm.JvmInstr)
    (st : NdMainState) (args : List (Nat × NdMainVal)) (rest : List NdMainVal) (fuel : Nat := 60) :
    Option (Option NdMainState ⊕ Option NdMainVal) :=
  match Jvm.runJvmResFast hooks fuel prog 0 prog (ndMainInitState args st.heap st.jvmHeap) with
  | some (rv, endSt) =>
    some (.inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap }))
  | _ => some (.inr none)

/-- Level-1 hooks wiring lifted `rememberNavDisplayState$3` (ctor + getters), `onDispose$1`,
    `compareByDescending${1,2}` ctors, and `removeAll` predicate (`rememberNavDisplayState$lambda$9$0$0`). -/
private def ndMainInnerHooks : Jvm.JvmHooks NdMainExt NdMainHeap :=
  ndMainMkHooks
    (runInvokeSpecial := fun st cls method _desc =>
      if method != "<init>" then none
      else match cls, st.stack with
      | "com/alexvanyo/composelife/navigation/NavDisplayKt$rememberNavDisplayState$3",
          excl :: oacs :: acs :: recv :: rest =>
        ndMainSubVoid ndMainBaseHooks NavDisplayKt_rememberNavDisplayState_3_init_prog
          st [(0, recv), (1, acs), (2, oacs), (3, excl)] rest 30
      | "com/alexvanyo/composelife/navigation/NavDisplayKt$rememberNavDisplayState$lambda$8$0$$inlined$onDispose$1",
          recv :: rest =>
        ndMainSubVoid ndMainBaseHooks NavDisplayKt_rememberNavDisplayState_lambda_8_0__inlined_onDispose_1_init_prog
          st [(0, recv)] rest 20
      | "com/alexvanyo/composelife/navigation/NavDisplayKt$rememberNavDisplayState$lambda$9$0$$inlined$onDispose$1",
          recv :: rest =>
        ndMainSubVoid ndMainBaseHooks NavDisplayKt_rememberNavDisplayState_lambda_9_0__inlined_onDispose_1_init_prog
          st [(0, recv)] rest 20
      | "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$$inlined$compareByDescending$1",
          ss :: recv :: rest =>
        ndMainSubVoid ndMainBaseHooks
          NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0__inlined_compareByDescending_1_init_prog
          st [(0, recv), (1, ss)] rest 20
      | "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$$inlined$compareByDescending$2",
          ss :: recv :: rest =>
        ndMainSubVoid ndMainBaseHooks
          NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0__inlined_compareByDescending_2_init_prog
          st [(0, recv), (1, ss)] rest 20
      | _, _ => none)
    (runInvokeInterface := fun st cls method _desc =>
      if cls != "com/alexvanyo/composelife/navigation/NavDisplayState" then none
      else match method, st.stack with
      | "getAnimatedContentState", recv :: rest =>
        ndMainSubRet ndMainBaseHooks NavDisplayKt_rememberNavDisplayState_3_getAnimatedContentState_prog
          st [(0, recv)] rest 20
      | "getOverlayAnimatedContentState", recv :: rest =>
        ndMainSubRet ndMainBaseHooks NavDisplayKt_rememberNavDisplayState_3_getOverlayAnimatedContentState_prog
          st [(0, recv)] rest 20
      | "getEntriesToExcludeFromCurrentScene", recv :: rest =>
        ndMainSubRet ndMainBaseHooks NavDisplayKt_rememberNavDisplayState_3_getEntriesToExcludeFromCurrentScene_prog
          st [(0, recv)] rest 20
      | _, _ => none)
    (runInvokeStatic := fun st cls method _desc =>
      match cls, method, st.stack with
      | "kotlin/collections/CollectionsKt", "removeAll",
          .ext (.lambdaObj "notInSet" [targetSet]) :: .ext (.stateSetRef id) :: rest =>
        if h : id < st.heap.stateSets.size then
          let keep (el : NdMainVal) : Bool :=
            match Jvm.runJvmValFast ndMainBaseHooks 30 NavDisplayKt_rememberNavDisplayState_lambda_9_0_0_prog 0
                NavDisplayKt_rememberNavDisplayState_lambda_9_0_0_prog
                (ndMainInitState [(0, targetSet), (1, el)] st.heap st.jvmHeap) with
            | some (.i32 0) => true
            | _ => false
          let xs' := st.heap.stateSets[id].filter keep
          let hp' := { st.heap with stateSets := st.heap.stateSets.set id xs' h }
          some (.inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest, heap := hp' }))
        else some (.inr none)
      | _, _, _ => none)

/-- Top-level compositional hooks executing lifted `rememberNavDisplayState_prog` from
    `CrossfadePredictiveNavDisplay` and `MaterialPredictiveNavDisplay`, and recording exact
    forwarded recomposition calls from `lambda$1`. -/
private def ndMainHooks : Jvm.JvmHooks NdMainExt NdMainHeap :=
  { ndMainInnerHooks with
    stepInvokeStatic := fun st cls method desc =>
      if cls == "com/alexvanyo/composelife/navigation/NavDisplayKt" then
        match method, st.stack with
        | "rememberNavDisplayState", .i32 ch :: comp :: navTr :: scSt :: rest =>
          match ndMainSubRet ndMainInnerHooks NavDisplayKt_rememberNavDisplayState_prog
              st [(0, scSt), (1, navTr), (2, comp), (3, .i32 ch)] rest 1600 with
          | some r => r
          | none => .inr none
        | "CrossfadePredictiveNavDisplay",
            .i32 defM :: .i32 ch :: _comp :: .i32 anim :: spec :: align :: mod :: navTr :: scSt :: rest =>
          let call : NdRecomposeCall := {
            target := "CrossfadePredictiveNavDisplay"
            sceneState := scSt, transitionState := navTr, modifier := mod, alignment := align,
            animSpec := spec, animateInternal := anim, clipUsingWindowShape := none,
            changed := ch, defaultMask := defM
          }
          let hp' := { st.heap with recomposeCalls := st.heap.recomposeCalls ++ [call] }
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
        | "MaterialPredictiveNavDisplay",
            .i32 defM :: .i32 ch :: _comp :: .i32 clipW :: .i32 anim :: spec :: align :: mod :: navTr :: scSt :: rest =>
          let call : NdRecomposeCall := {
            target := "MaterialPredictiveNavDisplay"
            sceneState := scSt, transitionState := navTr, modifier := mod, alignment := align,
            animSpec := spec, animateInternal := anim, clipUsingWindowShape := some clipW,
            changed := ch, defaultMask := defM
          }
          let hp' := { st.heap with recomposeCalls := st.heap.recomposeCalls ++ [call] }
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
        | _, _ => ndMainInnerHooks.stepInvokeStatic st cls method desc
      else
        ndMainInnerHooks.stepInvokeStatic st cls method desc }

/-! ### 1. `rememberNavDisplayState` Helper Lambdas (`lambda$0$0`, `lambda$1$0`, `lambda$8$0`, `lambda$9$0$0`, `lambda$9$0`) -/

theorem navDisplay_rememberState_keyLambdas_equiv (clsTag : String) (k : Nat) (es : List Nat) :
    Jvm.runJvm ndMainBaseHooks 20 NavDisplayKt_rememberNavDisplayState_lambda_0_0_prog
      (ndMainInitState [(0, .ext (.scene clsTag k es))]) =
      some (.pair (.ext (.kClass clsTag)) (.boxedInt (UInt32.ofNat k))) ∧
    Jvm.runJvm ndMainBaseHooks 25 NavDisplayKt_rememberNavDisplayState_lambda_1_0_prog
      (ndMainInitState [(0, .ext (.overlayScene clsTag k es))]) =
      some (.pair (.ext (.kClass clsTag)) (.boxedInt (UInt32.ofNat k))) ∧
    Jvm.runJvm ndMainBaseHooks 25 NavDisplayKt_rememberNavDisplayState_lambda_1_0_prog
      (ndMainInitState [(0, .null)]) = some .null := by
  jvm_prove

theorem navDisplay_rememberState_disposableLambdas_equiv :
    let k1 : NdMainVal := .pair (.ext (.kClass "S")) (.boxedInt 1)
    let k2 : NdMainVal := .pair (.ext (.kClass "S")) (.boxedInt 2)
    let hp8 : NdMainHeap := { stateSets := #[[k1]], mutSets := #[[k1, k2]] }
    let hp9 : NdMainHeap := {
      stateSets := #[[k1, k2]]
      stateMaps := #[[(k1, .ext (.scene "S" 1 [10])), (k2, .ext (.scene "S" 2 [20]))]]
    }
    -- lambda$8$0 syncs previousMostRecentTargetSceneKeys when order/elements differ
    (∃ endSt,
      Jvm.runJvmRes ndMainInnerHooks 50 NavDisplayKt_rememberNavDisplayState_lambda_8_0_prog
        (ndMainInitState [(0, .ext (.mutSetRef 0)), (1, .ext (.stateSetRef 0)), (2, .ext .unitObj)] hp8) =
        some (.heapRef 0, endSt) ∧
      endSt.heap.stateSets[0]? = some [k1, k2]) ∧
    -- lambda$9$0$0 returns true (1) iff key is NOT in active target set
    Jvm.runJvm ndMainBaseHooks 20 NavDisplayKt_rememberNavDisplayState_lambda_9_0_0_prog
      (ndMainInitState [(0, .ext (.valSet [k2])), (1, k1)]) = some (.i32 1) ∧
    Jvm.runJvm ndMainBaseHooks 20 NavDisplayKt_rememberNavDisplayState_lambda_9_0_0_prog
      (ndMainInitState [(0, .ext (.valSet [k2])), (1, k2)]) = some (.i32 0) ∧
    -- lambda$9$0 prunes stale key k1 from both previousMostRecentTargetSceneKeys and scenesInTransition
    (∃ endSt,
      Jvm.runJvmRes ndMainInnerHooks 120 NavDisplayKt_rememberNavDisplayState_lambda_9_0_prog
        (ndMainInitState
          [(0, .ext (.stateSetRef 0)), (1, .ext (.stateMapRef 0)),
           (2, .ext (.valSet [k2])), (3, .ext .unitObj)] hp9) =
        some (.heapRef 0, endSt) ∧
      endSt.heap.stateSets[0]? = some [k2] ∧
      endSt.heap.stateMaps[0]? = some [(k2, .ext (.scene "S" 2 [20]))]) := by
  jvm_prove

/-! ### 2. `CrossfadePredictiveNavDisplay` & `MaterialPredictiveNavDisplay` Scene Content & Recompose Lambdas -/

theorem navDisplay_sceneContentLambdas_equiv :
    let sc : NdMainVal := .ext (.scene "Main" 7 [100])
    let ov : NdMainVal := .ext (.overlayScene "Ov" 9 [200])
    let scKey : NdMainVal := .pair (.ext (.kClass "Main")) (.boxedInt 7)
    let ovKey : NdMainVal := .pair (.ext (.kClass "Ov")) (.boxedInt 9)
    let exclMap : NdMainVal := .ext (.valMap [(scKey, .ext (.valSet [.boxedInt 99])), (ovKey, .ext (.valSet []))])
    let jhNds : Jvm.JvmHeap NdMainExt := {
      objects := #[.instance "com/alexvanyo/composelife/navigation/NavDisplayKt$rememberNavDisplayState$3"
        [("$entriesToExcludeFromCurrentScene", exclMap)]]
    }
    let hpExec : NdMainHeap := { shouldExecute := true }
    let hpSkip : NdMainHeap := { shouldExecute := false }
    -- Crossfade inner & outer lambdas (execute + null overlay + skip)
    (∃ endSt,
      Jvm.runJvmRes ndMainInnerHooks 60 NavDisplayKt_CrossfadePredictiveNavDisplay_lambda_0_0_0_prog
        (ndMainInitState [(0, sc), (1, .ext .composer), (2, .i32 0)] hpExec) = some (.ext .unitObj, endSt) ∧
      endSt.heap.invokedSceneContents = [7]) ∧
    (∃ endSt,
      Jvm.runJvmRes ndMainInnerHooks 100 NavDisplayKt_CrossfadePredictiveNavDisplay_lambda_0_0_prog
        (ndMainInitState [(0, .heapRef 0), (1, sc), (2, .ext .composer), (3, .i32 0)] hpExec jhNds) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.providedExcluded = [.ext (.valSet [.boxedInt 99])]) ∧
    (∃ endSt,
      Jvm.runJvmRes ndMainInnerHooks 60 NavDisplayKt_CrossfadePredictiveNavDisplay_lambda_0_1_0_prog
        (ndMainInitState [(0, ov), (1, .ext .composer), (2, .i32 0)] hpExec) = some (.ext .unitObj, endSt) ∧
      endSt.heap.invokedSceneContents = [9]) ∧
    (∃ endSt,
      Jvm.runJvmRes ndMainInnerHooks 100 NavDisplayKt_CrossfadePredictiveNavDisplay_lambda_0_1_prog
        (ndMainInitState [(0, .heapRef 0), (1, ov), (2, .ext .composer), (3, .i32 0)] hpExec jhNds) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.providedExcluded = [.ext (.valSet [])]) ∧
    (∃ endSt,
      Jvm.runJvmRes ndMainInnerHooks 100 NavDisplayKt_CrossfadePredictiveNavDisplay_lambda_0_1_prog
        (ndMainInitState [(0, .heapRef 0), (1, .null), (2, .ext .composer), (3, .i32 0)] hpExec jhNds) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.providedExcluded = []) ∧
    -- Material inner & outer lambdas (execute + null overlay + skip)
    (∃ endSt,
      Jvm.runJvmRes ndMainInnerHooks 60 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_2_0_prog
        (ndMainInitState [(0, sc), (1, .ext .composer), (2, .i32 0)] hpExec) = some (.ext .unitObj, endSt) ∧
      endSt.heap.invokedSceneContents = [7]) ∧
    (∃ endSt,
      Jvm.runJvmRes ndMainInnerHooks 100 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_2_prog
        (ndMainInitState [(0, .heapRef 0), (1, sc), (2, .ext .composer), (3, .i32 0)] hpExec jhNds) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.providedExcluded = [.ext (.valSet [.boxedInt 99])]) ∧
    (∃ endSt,
      Jvm.runJvmRes ndMainInnerHooks 60 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_4_0_prog
        (ndMainInitState [(0, ov), (1, .ext .composer), (2, .i32 0)] hpExec) = some (.ext .unitObj, endSt) ∧
      endSt.heap.invokedSceneContents = [9]) ∧
    (∃ endSt,
      Jvm.runJvmRes ndMainInnerHooks 100 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_4_prog
        (ndMainInitState [(0, .heapRef 0), (1, ov), (2, .ext .composer), (3, .i32 0)] hpExec jhNds) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.providedExcluded = [.ext (.valSet [])]) ∧
    (∃ endSt,
      Jvm.runJvmRes ndMainInnerHooks 60 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_4_prog
        (ndMainInitState [(0, .heapRef 0), (1, ov), (2, .ext .composer), (3, .i32 0)] hpSkip jhNds) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.skippedToGroupEnd = true ∧
      endSt.heap.providedExcluded = []) := by
  jvm_prove

/-- Exact argument forwarding for both `updateScope` recomposition lambdas
    (`CrossfadePredictiveNavDisplay$lambda$1` and `MaterialPredictiveNavDisplay$lambda$1`):
    forwards every captured argument verbatim and applies `updateChangedFlags(changed ||| 1)`. -/
theorem navDisplay_updateScope_recomposeLambdas_equiv
    (modId alignId specId : Nat) (animInt clipWin changed defMask : UInt32) :
    let ss : NdMainVal := .ext (.sceneState (.scene "Main" 1 [10]) [] [])
    let tr : NdMainVal := .ext .navIdle
    let mod : NdMainVal := .ext (.modifier modId)
    let align : NdMainVal := .ext (.alignment alignId)
    let spec : NdMainVal := .ext (.animSpec specId)
    (∃ endSt,
      Jvm.runJvmRes ndMainHooks 30 NavDisplayKt_CrossfadePredictiveNavDisplay_lambda_1_prog
        (ndMainInitState
          [(0, ss), (1, tr), (2, mod), (3, align), (4, spec), (5, .i32 animInt),
           (6, .i32 changed), (7, .i32 defMask), (8, .ext .composer), (9, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = [{
        target := "CrossfadePredictiveNavDisplay"
        sceneState := ss, transitionState := tr, modifier := mod, alignment := align,
        animSpec := spec, animateInternal := animInt, clipUsingWindowShape := none,
        changed := ndMainUpdateChangedFlags (changed ||| 1), defaultMask := defMask
      }]) ∧
    (∃ endSt,
      Jvm.runJvmRes ndMainHooks 30 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_1_prog
        (ndMainInitState
          [(0, ss), (1, tr), (2, mod), (3, align), (4, spec), (5, .i32 animInt), (6, .i32 clipWin),
           (7, .i32 changed), (8, .i32 defMask), (9, .ext .composer), (10, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = [{
        target := "MaterialPredictiveNavDisplay"
        sceneState := ss, transitionState := tr, modifier := mod, alignment := align,
        animSpec := spec, animateInternal := animInt, clipUsingWindowShape := some clipWin,
        changed := ndMainUpdateChangedFlags (changed ||| 1), defaultMask := defMask
      }]) := by
  jvm_prove

/-! ### 3. `rememberNavDisplayState` Predictive-Back & Scene Integrity Theorems -/

/-- `rememberNavDisplayState` under `NavigationEventTransitionState.Idle`:
    produces `TargetState.Single(sceneState.currentScene)` for main content and
    `TargetState.Single(null)` when there are no overlays, with zero dropped/duplicated scenes
    and empty exclusion set for the sole visible scene. -/
theorem navDisplay_rememberNavDisplayState_idle_equiv :
    let scCur : NdMainExt := .scene "Main" 1 [10, 20]
    let scKey : NdMainVal := .pair (.ext (.kClass "Main")) (.boxedInt 1)
    let ss : NdMainVal := .ext (.sceneState scCur [] [])
    ∃ endSt,
      Jvm.runJvmRes ndMainInnerHooks 1000 NavDisplayKt_rememberNavDisplayState_prog
        (ndMainInitState [(0, ss), (1, .ext .navIdle), (2, .ext .composer), (3, .i32 0)]) =
        some (.heapRef 7, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "$animatedContentState" =
        some (.ext (.animatedContentState "rememberNavDisplayStateTargetState" (.heapRef 0) [scKey])) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "current" = some (.ext scCur) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "provisional" = none ∧
      endSt.jvmHeap.readField? (.heapRef 7) "$entriesToExcludeFromCurrentScene" =
        some (.ext (.valMap [(scKey, .ext (.valSet []))])) ∧
      endSt.heap.disposableEffectCount = 2 := by
  jvm_prove

/-- `rememberNavDisplayState` under `NavigationEventTransitionState.InProgress` with non-empty
    `previousScenes`: builds `TargetState.InProgress(current = currentScene, provisional = previousScenes.last(),
    progress = latestEvent.progress, metadata = transitionState)` and computes `entriesToExcludeFromCurrentScene`
    so the provisional scene's entries are excluded from `currentScene` while provisional itself has empty exclusion. -/
theorem navDisplay_rememberNavDisplayState_inProgress_withPrevious_equiv (prog : Float32) :
    let scPrev : NdMainExt := .scene "Main" 1 [10]
    let scCur : NdMainExt := .scene "Main" 2 [20]
    let kPrev : NdMainVal := .pair (.ext (.kClass "Main")) (.boxedInt 1)
    let kCur : NdMainVal := .pair (.ext (.kClass "Main")) (.boxedInt 2)
    let ss : NdMainVal := .ext (.sceneState scCur [scPrev] [])
    let tr : NdMainVal := .ext (.navInProgress 0 prog)
    ∃ endSt,
      Jvm.runJvmRes ndMainInnerHooks 1400 NavDisplayKt_rememberNavDisplayState_prog
        (ndMainInitState [(0, ss), (1, tr), (2, .ext .composer), (3, .i32 0)]) =
        some (.heapRef 10, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 10) "$animatedContentState" =
        some (.ext (.animatedContentState "rememberNavDisplayStateTargetState" (.heapRef 0) [kCur, kPrev])) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "current" = some (.ext scCur) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "provisional" = some (.ext scPrev) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "progress" = some (.f32 prog) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "metadata" = some tr ∧
      endSt.jvmHeap.readField? (.heapRef 10) "$entriesToExcludeFromCurrentScene" =
        some (.ext (.valMap [(kPrev, .ext (.valSet [])), (kCur, .ext (.valSet [.boxedInt 10]))])) := by
  jvm_prove

/-- `rememberNavDisplayState` under `NavigationEventTransitionState.InProgress` with EMPTY
    `previousScenes`: falls back cleanly to `TargetState.Single(sceneState.currentScene)`
    (preserving the "Back always reaches exit cleanly" invariant). -/
theorem navDisplay_rememberNavDisplayState_inProgress_emptyPrevious_equiv (prog : Float32) :
    let scCur : NdMainExt := .scene "Main" 1 [10]
    let scKey : NdMainVal := .pair (.ext (.kClass "Main")) (.boxedInt 1)
    let ss : NdMainVal := .ext (.sceneState scCur [] [])
    let tr : NdMainVal := .ext (.navInProgress 0 prog)
    ∃ endSt,
      Jvm.runJvmRes ndMainInnerHooks 1000 NavDisplayKt_rememberNavDisplayState_prog
        (ndMainInitState [(0, ss), (1, tr), (2, .ext .composer), (3, .i32 0)]) =
        some (.heapRef 7, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "$animatedContentState" =
        some (.ext (.animatedContentState "rememberNavDisplayStateTargetState" (.heapRef 0) [scKey])) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "current" = some (.ext scCur) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "provisional" = none ∧
      endSt.jvmHeap.readField? (.heapRef 7) "$entriesToExcludeFromCurrentScene" =
        some (.ext (.valMap [(scKey, .ext (.valSet []))])) := by
  jvm_prove

/-! ### 4. `CrossfadePredictiveNavDisplay` & `MaterialPredictiveNavDisplay` Compositional Behavioral Theorems -/

/-- `CrossfadePredictiveNavDisplay` full execution (composing lifted `rememberNavDisplayState`)
    and recomposition skip (`shouldExecute = false` → `skipToGroupEnd()`, zero side effects). -/
theorem navDisplay_crossfadePredictiveNavDisplay_equiv :
    let scCur : NdMainExt := .scene "Main" 1 [10]
    let scKey : NdMainVal := .pair (.ext (.kClass "Main")) (.boxedInt 1)
    let ss : NdMainVal := .ext (.sceneState scCur [] [])
    let tr : NdMainVal := .ext .navIdle
    let mod : NdMainVal := .ext (.modifier 1)
    let align : NdMainVal := .ext (.alignment 0)
    let spec : NdMainVal := .ext (.animSpec 1)
    let slots : List (Nat × NdMainVal) := [
      (0, ss), (1, tr), (2, mod), (3, align), (4, spec),
      (5, .i32 0), (6, .ext .composer), (7, .i32 0), (8, .i32 0)
    ]
    (∃ endSt,
      Jvm.runJvmRes ndMainHooks 450 NavDisplayKt_CrossfadePredictiveNavDisplay_prog
        (ndMainInitState slots { shouldExecute := true, returnRestartScope := true }) =
        some (.unit, endSt) ∧
      endSt.heap.skippedToGroupEnd = false ∧
      endSt.heap.animatedContentCalls = [
        { label := "rememberNavDisplayStateTargetState", targetStateRef := .heapRef 0,
          activeKeys := [scKey], hasTransitionSpec := false, hasComparator := false },
        { label := "rememberNavDisplayStateOverlayTargetState", targetStateRef := .heapRef 1,
          activeKeys := [], hasTransitionSpec := false, hasComparator := false }
      ] ∧
      endSt.jvmHeap.readField? (.heapRef 0) "current" = some (.ext scCur) ∧
      endSt.heap.registeredScopeLambda =
        some (.ext (.lambdaObj "xfadeRecompose" [ss, tr, mod, align, spec, .i32 0, .i32 0, .i32 0]))) ∧
    (∃ endSt,
      Jvm.runJvmRes ndMainHooks 200 NavDisplayKt_CrossfadePredictiveNavDisplay_prog
        (ndMainInitState slots { shouldExecute := false, returnRestartScope := true }) =
        some (.unit, endSt) ∧
      endSt.heap.skippedToGroupEnd = true ∧
      endSt.heap.animatedContentCalls = [] ∧
      endSt.heap.disposableEffectCount = 0 ∧
      endSt.jvmHeap = {} ∧
      endSt.heap.registeredScopeLambda =
        some (.ext (.lambdaObj "xfadeRecompose" [ss, tr, mod, align, spec, .i32 0, .i32 0, .i32 0]))) := by
  jvm_prove

/-- **Master Predictive-Back Navigation & Scene Integrity Invariants** over lifted
    `NavDisplayKt.MaterialPredictiveNavDisplay` bytecode (composing lifted `rememberNavDisplayState`,
    `rememberNavDisplayState$3`, and `compareByDescending${1,2}`):
    1. **Idle**: `NavigationEventTransitionState.Idle` displays `TargetState.Single(sceneState.currentScene)`
       with no dropped/duplicated scenes and registers exact `updateScope` arguments.
    2. **InProgress with non-empty `previousScenes`**: transitions cleanly between `currentScene` and
       `previousScenes.last()` with exact `progress` and `metadata`, equipping `AnimatedContent` with
       the Material predictive-back `transitionSpec` and `targetRenderingComparator`.
    3. **InProgress with empty `previousScenes`**: falls back cleanly to `TargetState.Single(sceneState.currentScene)`
       (preserving "Back always reaches exit cleanly").
    4. **Recomposition Skip**: when `shouldExecute = false`, calls `skipToGroupEnd()` with zero
       side effects (zero `AnimatedContent` calls, zero `DisposableEffect`s, unchanged JVM heap)
       and preserves exact `updateScope` argument forwarding. -/
theorem navDisplay_materialPredictiveNavDisplay_invariants_equiv (prog : Float32) :
    let scPrev : NdMainExt := .scene "Main" 1 [10]
    let scCur : NdMainExt := .scene "Main" 2 [20]
    let kPrev : NdMainVal := .pair (.ext (.kClass "Main")) (.boxedInt 1)
    let kCur : NdMainVal := .pair (.ext (.kClass "Main")) (.boxedInt 2)
    let ssSingle : NdMainVal := .ext (.sceneState scCur [] [])
    let ssTwo : NdMainVal := .ext (.sceneState scCur [scPrev] [])
    let mod : NdMainVal := .ext (.modifier 1)
    let align : NdMainVal := .ext (.alignment 0)
    let spec : NdMainVal := .ext (.animSpec 1)
    let mkSlots (ss tr : NdMainVal) : List (Nat × NdMainVal) := [
      (0, ss), (1, tr), (2, mod), (3, align), (4, spec),
      (5, .i32 0), (6, .i32 0), (7, .ext .composer), (8, .i32 0), (9, .i32 0)
    ]
    -- 1. Idle: displays TargetState.Single(currentScene), no dropped/duplicated scenes
    (∃ endSt,
      Jvm.runJvmRes ndMainHooks 500 NavDisplayKt_MaterialPredictiveNavDisplay_prog
        (ndMainInitState (mkSlots ssSingle (.ext .navIdle)) { shouldExecute := true, returnRestartScope := true }) =
        some (.unit, endSt) ∧
      endSt.heap.skippedToGroupEnd = false ∧
      endSt.heap.animatedContentCalls = [
        { label := "rememberNavDisplayStateTargetState", targetStateRef := .heapRef 0,
          activeKeys := [kCur], hasTransitionSpec := true, hasComparator := true },
        { label := "rememberNavDisplayStateOverlayTargetState", targetStateRef := .heapRef 1,
          activeKeys := [], hasTransitionSpec := false, hasComparator := true }
      ] ∧
      endSt.jvmHeap.readField? (.heapRef 0) "current" = some (.ext scCur) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "provisional" = none ∧
      endSt.heap.registeredScopeLambda =
        some (.ext (.lambdaObj "matRecompose" [ssSingle, .ext .navIdle, mod, align, spec, .i32 0, .i32 0, .i32 0, .i32 0]))) ∧
    -- 2. InProgress with non-empty previousScenes: transitions cleanly between currentScene and previousScenes.last()
    (∃ endSt,
      Jvm.runJvmRes ndMainHooks 500 NavDisplayKt_MaterialPredictiveNavDisplay_prog
        (ndMainInitState (mkSlots ssTwo (.ext (.navInProgress 0 prog))) { shouldExecute := true, returnRestartScope := true }) =
        some (.unit, endSt) ∧
      endSt.heap.skippedToGroupEnd = false ∧
      endSt.heap.animatedContentCalls = [
        { label := "rememberNavDisplayStateTargetState", targetStateRef := .heapRef 0,
          activeKeys := [kCur, kPrev], hasTransitionSpec := true, hasComparator := true },
        { label := "rememberNavDisplayStateOverlayTargetState", targetStateRef := .heapRef 1,
          activeKeys := [], hasTransitionSpec := false, hasComparator := true }
      ] ∧
      endSt.jvmHeap.readField? (.heapRef 0) "current" = some (.ext scCur) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "provisional" = some (.ext scPrev) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "progress" = some (.f32 prog) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "metadata" = some (.ext (.navInProgress 0 prog))) ∧
    -- 3. InProgress with empty previousScenes: falls back cleanly to TargetState.Single(currentScene)
    (∃ endSt,
      Jvm.runJvmRes ndMainHooks 500 NavDisplayKt_MaterialPredictiveNavDisplay_prog
        (ndMainInitState (mkSlots ssSingle (.ext (.navInProgress 0 prog))) { shouldExecute := true, returnRestartScope := true }) =
        some (.unit, endSt) ∧
      endSt.heap.skippedToGroupEnd = false ∧
      endSt.heap.animatedContentCalls = [
        { label := "rememberNavDisplayStateTargetState", targetStateRef := .heapRef 0,
          activeKeys := [kCur], hasTransitionSpec := true, hasComparator := true },
        { label := "rememberNavDisplayStateOverlayTargetState", targetStateRef := .heapRef 1,
          activeKeys := [], hasTransitionSpec := false, hasComparator := true }
      ] ∧
      endSt.jvmHeap.readField? (.heapRef 0) "current" = some (.ext scCur) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "provisional" = none) ∧
    -- 4. Recomposition skip: zero side effects & exact updateScope registration
    (∃ endSt,
      Jvm.runJvmRes ndMainHooks 200 NavDisplayKt_MaterialPredictiveNavDisplay_prog
        (ndMainInitState (mkSlots ssTwo (.ext (.navInProgress 0 prog))) { shouldExecute := false, returnRestartScope := true }) =
        some (.unit, endSt) ∧
      endSt.heap.skippedToGroupEnd = true ∧
      endSt.heap.animatedContentCalls = [] ∧
      endSt.heap.disposableEffectCount = 0 ∧
      endSt.jvmHeap = {} ∧
      endSt.heap.registeredScopeLambda =
        some (.ext (.lambdaObj "matRecompose" [ssTwo, .ext (.navInProgress 0 prog), mod, align, spec, .i32 0, .i32 0, .i32 0, .i32 0]))) := by
  jvm_prove

end Navigation.KotlinJvmVerification
