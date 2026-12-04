import OMAStatements.S_oeis_a145647

namespace OMA.S_oeis_a145647

theorem gap_14_bad :
    gap 14 ≠ 2 * gap (14 - 1) - 2 * gap (14 - 2) + 2 * gap (14 - 3) - gap (14 - 4) := by
  simp only [gap, wavelength]
  norm_num

end OMA.S_oeis_a145647

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a145647.main) := by
  intro h
  exact OMA.S_oeis_a145647.gap_14_bad (h.2.2 14 (by norm_num))
