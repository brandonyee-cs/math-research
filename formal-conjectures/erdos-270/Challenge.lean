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
# Challenge: Erdős Problem 270, the linear case

Definition and statement copied verbatim from google-deepmind/formal-conjectures at commit 2ece0898
(`FormalConjectures/ErdosProblems/270.lean`); only the category/AMS attributes, which belong to that
repository, are omitted.
-/

open Filter

namespace Erdos270

/-- The series $\sum_{n\geq 1} \frac{1}{(n+1)\cdots (n+f(n))}$, indexed from $0$. -/
noncomputable def series (f : ℕ → ℕ) : ℝ :=
  ∑' n : ℕ, (∏ i ∈ Finset.Icc (n + 2) (n + 1 + f (n + 1)), (i : ℝ))⁻¹

/-- The case $f(n)=n$ has a positive answer, as observed by Crmarić and Kovač [Ko26]:
$\sum_{n\geq 1} n!/(2n)!$ is irrational. -/
theorem erdos_270.variants.linear : Irrational (series id) := by
  sorry

end Erdos270
