/-
Copyright 2026 The Formal Conjectures Authors.
Modifications copyright 2026 Brandon Yee.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

@[expose] public section

/-!
# Challenge: Erdős Problem 83, the extremal family

Statement copied verbatim from google-deepmind/formal-conjectures at commit 2ece0898
(`FormalConjectures/ErdosProblems/83.lean`); only the category/AMS attributes, which belong to that
repository, are omitted.
-/

namespace Erdos83

/--
The bound in [erdős_83](https://www.erdosproblems.com/83) is attained by the family of all
subsets of $[4n]$ of size $2n$ containing at least $n+1$ elements from $[2n]$.
-/
theorem erdos_83.variants.extremal (n : ℕ) :
    ∃ F : Finset (Finset (Fin (4 * n))), (∀ A ∈ F, A.card = 2 * n) ∧
      (∀ A ∈ F, ∀ B ∈ F, 2 ≤ (A ∩ B).card) ∧
      F.card = ((4 * n).choose (2 * n) - (2 * n).choose n ^ 2) / 2 := by
  sorry

end Erdos83
