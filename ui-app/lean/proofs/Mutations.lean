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

import ComposeJvmSemantics
import models.InfoItemUiModel
import models.ActionCardNavigationBarUiModel

namespace UiApp.Mutations
open UiApp.InfoItemUiModel
open UiApp.ActionCardNavigationBarUiModel
open ComposeJvm

/-- Model mutation: emitting a `Checkbox` when not editing violates `infoItemTrailing_checkbox_iff_editing`. -/
theorem mutation_checkbox_when_not_editing_detectable :
    UiNode.existsNode (fun | .checkbox _ _ _ => true | _ => false)
      (infoItemTrailingUi false true) = false := rfl

/-- Model mutation: omitting `semantics(mergeDescendants = true)` violates `infoItemBox_always_merges_semantics`. -/
theorem mutation_missing_merge_semantics_detectable :
    UiNode.existsNode
      (fun | .layout "Box" mods _ => mods.contains (.semantics true) | _ => false)
      [.layout "Box" [] []] = false := rfl

/-- Model mutation: hiding `InfoItem` (`isEditing = false, isChecked = false`) must emit zero child nodes inside
    `AnimatedVisibility`; emitting children when hidden is detectable. -/
theorem mutation_infoItem_hidden_children_detectable (label : String) :
    infoItemUi false false label ≠ [.animatedVisibility false [] (infoItemBoxUi false false label)] := by
  intro h
  simp [infoItemUi, infoItemBoxUi] at h

/-- Model mutation: selecting two navigation tabs at once violates mutual exclusion (`countNodes = 1`). -/
theorem mutation_navBar_two_selected_detectable :
    UiNode.countNodes (fun | .navigationBarItem true _ _ _ _ => true | _ => false)
      [.navigationBar 0xFF10101000000000 []
        [.navigationBarItem true "s" [] [.text "Speed" []] [],
         .navigationBarItem true "e" [] [.text "Edit" []] [],
         .navigationBarItem false "st" [] [.text "Settings" []] []]] ≠ 1 := by
  decide

/-- Bytecode mutation: swapping `isChecked` toggle polarity (`iconst 0`/`iconst 1`) in `InfoItem$lambda$0$0$0`
    is detected by the JVM interpreter. -/
theorem mutation_infoItem_toggle_bytecode_detectable :
    let hooks : Jvm.JvmHooks (ComposeExt Unit) (ComposeHeap Unit Bool) :=
      mkComposeHooks
        (userInvokeVirtual := fun st cls method _ args =>
          match cls, method, args with
          | "InfoContent", "isChecked", [.ext (.user ())] =>
            some (some (.i32 (if st.heap.user then 1 else 0)), st.jvmHeap, st.heap)
          | "InfoContent", "setChecked", [.ext (.user ()), b] =>
            (extractBool? b).map fun bv =>
              (none, st.jvmHeap, { st.heap with user := bv })
          | _, _, _ => none)
    let goodProg : List Jvm.JvmInstr :=
      [.aload 0, .aload 0, .invokevirtual "InfoContent" "isChecked" "()Z",
       .ifne 6, .iconst 1, .goto 7, .iconst 0,
       .invokevirtual "InfoContent" "setChecked" "(Z)V", .vreturn]
    let buggyProg : List Jvm.JvmInstr :=
      [.aload 0, .aload 0, .invokevirtual "InfoContent" "isChecked" "()Z",
       .ifne 6, .iconst 0, .goto 7, .iconst 1,
       .invokevirtual "InfoContent" "setChecked" "(Z)V", .vreturn]
    let init := initComposeState [(0, .ext (.user ()))] { user := false }
    (Jvm.runJvmRes hooks 20 goodProg init).map (fun r => r.2.heap.user) ≠
      (Jvm.runJvmRes hooks 20 buggyProg init).map (fun r => r.2.heap.user) := by
  decide

/-- Bytecode mutation: swapping `onSpeedClicked$default` with `onEditClicked$default` in a tab click lambda
    is detected by the JVM interpreter. -/
theorem mutation_navBar_click_dispatch_bytecode_detectable :
    let hooks : Jvm.JvmHooks (ComposeExt Unit) (ComposeHeap Unit (Option ActionCardTab)) :=
      mkComposeHooks
        (userInvokeStatic := fun st cls method _ _ =>
          match cls, method with
          | "ActionCardState", "onSpeedClicked$default" =>
            some (none, st.jvmHeap, { st.heap with user := some .speed })
          | "ActionCardState", "onEditClicked$default" =>
            some (none, st.jvmHeap, { st.heap with user := some .edit })
          | _, _ => none)
    let speedProg : List Jvm.JvmInstr :=
      [.invokestatic "ActionCardState" "onSpeedClicked$default" "()V", .vreturn]
    let buggyEditProg : List Jvm.JvmInstr :=
      [.invokestatic "ActionCardState" "onEditClicked$default" "()V", .vreturn]
    let init := initComposeState [] { user := (none : Option ActionCardTab) }
    (Jvm.runJvmRes hooks 10 speedProg init).map (fun r => r.2.heap.user) ≠
      (Jvm.runJvmRes hooks 10 buggyEditProg init).map (fun r => r.2.heap.user) := by
  decide

/-- Hook mutation: failing closed (`none`) when a child composable lambda fails vs silently dropping children (`[]`)
    is distinguishable. -/
theorem mutation_child_lambda_fail_closed_detectable :
    let failClosedHooks : Jvm.JvmHooks (ComposeExt Unit) (ComposeHeap Unit Unit) :=
      mkComposeHooks (invokeComposableLambda := fun _ _ _ _ _ => none)
    let silentDropHooks : Jvm.JvmHooks (ComposeExt Unit) (ComposeHeap Unit Unit) :=
      mkComposeHooks (invokeComposableLambda := fun _ _ _ jh hp => some (jh, hp))
    let prog : List Jvm.JvmInstr :=
      [.aload 0, .aload 1, .iconst 0,
       .invokeinterface "kotlin/jvm/functions/Function2" "invoke"
         "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;", .areturn]
    let init := initComposeState [(0, .ext (.lambda "badChild" 0 2)), (1, .ext .composer)]
      { lambdas := [(0, ("badChild", []))], nextLambdaId := 1, user := () }
    (Jvm.runJvmRes failClosedHooks 10 prog init).isSome ≠
      (Jvm.runJvmRes silentDropHooks 10 prog init).isSome := by
  decide

end UiApp.Mutations
