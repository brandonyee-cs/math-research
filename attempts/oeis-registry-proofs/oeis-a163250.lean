import OMAStatements.S_oeis_a163250

namespace OMA.S_oeis_a163250

theorem fib_lower : ∀ n : ℕ, n ^ 2 + 4 * n + 8 ≤ Nat.fib (n + 6)
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
    have h0 := fib_lower n
    have h1 := fib_lower (n + 1)
    have hf : Nat.fib (n + 2 + 6) = Nat.fib (n + 6) + Nat.fib (n + 1 + 6) := by
      rw [show n + 2 + 6 = (n + 6) + 2 by ring, Nat.fib_add_two]
    rw [hf]
    nlinarith

end OMA.S_oeis_a163250

theorem OMA.solution : type_of% @OMA.S_oeis_a163250.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have e1 : m + 3 - 1 = m + 2 := by omega
  have e2 : m + 3 - 2 = m + 1 := by omega
  rw [e1, e2]
  simp only [OMA.S_oeis_a163250.a]
  have b1 := OMA.S_oeis_a163250.fib_lower (m + 1)
  have b2 := OMA.S_oeis_a163250.fib_lower (m + 2)
  have b3 := OMA.S_oeis_a163250.fib_lower (m + 3)
  have hf : Nat.fib (m + 3 + 6) = Nat.fib (m + 1 + 6) + Nat.fib (m + 2 + 6) := by
    rw [show m + 3 + 6 = (m + 1 + 6) + 2 by ring, Nat.fib_add_two,
      show m + 1 + 6 + 1 = m + 2 + 6 by ring]
  zify [b1, b2, b3]
  rw [hf]
  push_cast
  ring
