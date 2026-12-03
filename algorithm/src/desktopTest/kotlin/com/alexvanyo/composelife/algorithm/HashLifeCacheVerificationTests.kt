/*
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
 */

package com.alexvanyo.composelife.algorithm

import com.alexvanyo.composelife.lean.JvmBytecodeVerificationSpec
import com.alexvanyo.composelife.lean.verifyTheorem
import kotlin.test.Test

/**
 * Standard `@Test` suite verifying `HashLifeCache.kt` (`Cache`, `Equivalence.Wrapper`,
 * `FixedWrapper`, `ReusableWrapper`) against its live compiled JVM bytecode lifted into Lean 4.
 */
class HashLifeCacheVerificationTests {
    @Test
    fun cache_and_equivalence_wrapper_bytecode() {
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_cache_and_wrapper_semantics",
            leanBody = """
                |theorem real_cache_and_wrapper_semantics
                |    (k qKey pKey a b : String) (gen : UInt64)
                |    (loadFn : String → Jvm.JvmVal Empty) (isEqFn : String → String → Bool)
                |    (v : Jvm.JvmVal Empty) (hv : v.isCat2 = false) (lastGen minGen : Int64) (hlt : lastGen < minGen) :
                |    (let (mAddr, h0) := allocMap {} #[]
                |     let (gAddr, h1) := allocMap h0 #[]
                |     let (selfAddr, h2) := h1.alloc (.instance "com/alexvanyo/composelife/algorithm/Cache"
                |       [("load", .allocRef "load"), ("getGenerationIndex", .allocRef "getGen"),
                |        ("mutableMap", .heapRef mAddr), ("lastAccessedGenerationMap", .heapRef gAddr)])
                |     ∃ endSt,
                |       Jvm.runJvmRes (mkCacheHooks (genIndex := gen)) 60 Algorithm.RealJvmBytecode.Cache_get_prog
                |         (Jvm.initJvmState [(0, .heapRef selfAddr), (1, .str k)] (.i32 0) () h2) =
                |         some (.str ("loaded:" ++ k), endSt) ∧
                |       getMapEntries? endSt.jvmHeap mAddr = some #[.pair (.str k) (.str ("loaded:" ++ k))] ∧
                |       getMapEntries? endSt.jvmHeap gAddr = some #[.pair (.str k) (.boxedLong gen)]) ∧
                |    (let (mAddr, h0) := allocMap {} #[]
                |     let (gAddr, h1) := allocMap h0 #[]
                |     let (selfAddr, h2) := h1.alloc (.instance "com/alexvanyo/composelife/algorithm/Cache"
                |       [("load", .allocRef "load"), ("getGenerationIndex", .allocRef "getGen"),
                |        ("mutableMap", .heapRef mAddr), ("lastAccessedGenerationMap", .heapRef gAddr)])
                |     ∃ endSt,
                |       Jvm.runJvmRes (mkCacheHooks (loadFn := loadFn) (genIndex := gen) (permKey := pKey)) 80
                |         Algorithm.RealJvmBytecode.Cache_getWithQuery_prog
                |         (Jvm.initJvmState
                |           [(0, .heapRef selfAddr), (1, .str qKey), (2, .allocRef "createPerm")] (.i32 0) () h2) =
                |         some (loadFn pKey, endSt) ∧
                |       getMapEntries? endSt.jvmHeap mAddr = some #[.pair (.str pKey) (loadFn pKey)] ∧
                |       getMapEntries? endSt.jvmHeap gAddr = some #[.pair (.str pKey) (.boxedLong gen)]) ∧
                |    (let (mAddr, h0) := allocMap {} #[.pair (.str k) v]
                |     let (gAddr, h1) := allocMap h0 #[.pair (.str k) (.boxedLong lastGen.toUInt64)]
                |     let (selfAddr, h2) := h1.alloc (.instance "com/alexvanyo/composelife/algorithm/Cache"
                |       [("mutableMap", .heapRef mAddr), ("lastAccessedGenerationMap", .heapRef gAddr)])
                |     ∃ endSt,
                |       Jvm.runJvmRes cacheHooks 40 Algorithm.RealJvmBytecode.Cache_prune_prog
                |         (Jvm.initJvmState [(0, .heapRef selfAddr), (1, .i64 minGen.toUInt64)] (.i32 0) () h2) =
                |         some (.unit, endSt) ∧
                |       getMapEntries? endSt.jvmHeap mAddr = some #[] ∧
                |       getMapEntries? endSt.jvmHeap gAddr = some #[]) ∧
                |    (let (eq1, h0) := ({} : Jvm.JvmHeap Empty).alloc
                |       (.instance "com/alexvanyo/composelife/algorithm/Equivalence" [])
                |     let (w1, h1) := h0.alloc
                |       (.instance "com/alexvanyo/composelife/algorithm/Equivalence${'$'}FixedWrapper"
                |         [("equivalence", .heapRef eq1), ("value", .str a)])
                |     let (w2, h2) := h1.alloc
                |       (.instance "com/alexvanyo/composelife/algorithm/Equivalence${'$'}FixedWrapper"
                |         [("equivalence", .heapRef eq1), ("value", .str b)])
                |     Jvm.runJvm (mkCacheHooks (isEqFn := isEqFn)) 40
                |       Algorithm.RealJvmBytecode.Equivalence_Wrapper_equals_prog
                |       (Jvm.initJvmState [(0, .heapRef w1), (1, .heapRef w2)] (.i32 0) () h2) =
                |       some (.i32 (if isEqFn a b then 1 else 0))) ∧
                |    (let (selfAddr, h) := ({} : Jvm.JvmHeap Empty).alloc
                |       (.instance "com/alexvanyo/composelife/algorithm/Equivalence${'$'}ReusableWrapper"
                |         [("_value", .null)])
                |     Jvm.runJvm cacheHooks 30 Algorithm.RealJvmBytecode.Equivalence_ReusableWrapper_getValue_prog
                |       (Jvm.initJvmState [(0, .heapRef selfAddr)] (.i32 0) () h) = none) := by
                |  have h1 : Algorithm.RealJvmBytecode.Cache_get_prog =
                |      Algorithm.KotlinJvmBytecode.Cache_get_prog := rfl
                |  have h2 : Algorithm.RealJvmBytecode.Cache_getWithQuery_prog =
                |      Algorithm.KotlinJvmBytecode.Cache_getWithQuery_prog := rfl
                |  have h3 : Algorithm.RealJvmBytecode.Cache_prune_prog =
                |      Algorithm.KotlinJvmBytecode.Cache_prune_prog := rfl
                |  have h4 : Algorithm.RealJvmBytecode.Equivalence_Wrapper_equals_prog =
                |      Algorithm.KotlinJvmBytecode.Equivalence_Wrapper_equals_prog := rfl
                |  have h5 : Algorithm.RealJvmBytecode.Equivalence_ReusableWrapper_getValue_prog =
                |      Algorithm.KotlinJvmBytecode.Equivalence_ReusableWrapper_getValue_prog := rfl
                |  rw [h1, h2, h3, h4, h5]
                |  exact ⟨cache_get_miss_equiv (fun s => "loaded:" ++ s) gen k,
                |    cache_getWithQuery_miss_equiv loadFn gen qKey pKey,
                |    cache_prune_evicts_old_equiv k v hv lastGen minGen hlt,
                |    equivalence_wrapper_equals_sameEq_equiv isEqFn a b,
                |    equivalence_reusableWrapper_getValue_uninit_throws⟩
            """.trimMargin(),
        )
    }

    companion object {
        private val spec = JvmBytecodeVerificationSpec(
            moduleDirName = "algorithm",
            classResourcePath = "com/alexvanyo/composelife/algorithm/Cache.class",
            extraClassResourcePaths = listOf(
                "com/alexvanyo/composelife/algorithm/Equivalence\$Wrapper.class",
                "com/alexvanyo/composelife/algorithm/Equivalence\$FixedWrapper.class",
                "com/alexvanyo/composelife/algorithm/Equivalence\$ReusableWrapper.class",
            ),
            realBytecodeNamespace = "Algorithm.RealJvmBytecode",
            instrType = "Jvm.JvmInstr",
            requiredProgs = listOf(
                "Cache_get_prog",
                "Cache_getWithQuery_prog",
                "Cache_prune_prog",
                "Equivalence_Wrapper_equals_prog",
                "Equivalence_ReusableWrapper_getValue_prog",
            ),
            defaultImports = listOf(
                "models.HashLifeCacheModel",
                "theorems.HashLifeCacheModelTheorems",
                "KotlinJvmBytecode",
                "proofs.KotlinJvmEquiv.HashLifeCache",
            ),
            defaultOpens = listOf(
                "Algorithm.KotlinModel",
                "Algorithm.KotlinJvmVerification",
            ),
        )
    }
}
