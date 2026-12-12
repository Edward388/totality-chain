/-
  ym/VarDec — T45C-g7a step 4: every coordinate variable v < 2N² of a matrix is v = 2(iN + j) + r with i, j < N and
  r < 2, hence the substitution of the matrix of variables at o acts on a polynomial in the first matrix as the shift
  of its variables by o.
    par, dm_ex     v = 2k + r (r < 2);  k = iN + j (j < N)
    var_dec        the decomposition with i, j < N
    ev_sMatVar     evP ρ (sMat N (cmVar N o) v) = ρ (o + v) for v < 2N²
    ev_atVar       evP ρ (atM N (cmVar N o) f) = evP (v ↦ ρ (o + v)) f for f in the first matrix
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.SMatLook
import lib.NatLe

namespace VarDec

open LibRat Open.YangMills Open.YangMillsC Open.YangMillsC.Lem

theorem lt2_0 : 0 < 2 := Nat.lt_succ_of_le (Nat.zero_le 1)

theorem par : ∀ v : Nat, ∃ k r, r < 2 ∧ v = 2 * k + r
  | 0 => ⟨0, 0, lt2_0, rfl⟩
  | v + 1 => by
    obtain ⟨k, r, hr, e⟩ := par v
    rcases r with _ | _ | r'
    · exact ⟨k, 1, Nat.lt_succ_self 1, by rw [e]; all_goals rfl⟩
    · exact ⟨k + 1, 0, lt2_0, by rw [e]; all_goals rfl⟩
    · exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hr)) (Nat.not_succ_le_zero r')

theorem dm_ex (N : Nat) (hN : 0 < N) : ∀ k : Nat, ∃ i j, j < N ∧ k = i * N + j
  | 0 => ⟨0, 0, hN, by rw [Nat.zero_mul]; all_goals rfl⟩
  | k + 1 => by
    obtain ⟨i, j, hj, e⟩ := dm_ex N hN k
    cases MPIdent.le_cases (show j + 1 ≤ N from hj) with
    | inl ej =>
      refine ⟨i + 1, 0, hN, ?_⟩
      rw [e, HaarGenP.succ_mul' i N, ← ej]
      all_goals rfl
    | inr hl => exact ⟨i, j + 1, hl, by rw [e]; all_goals rfl⟩

theorem i_lt (N i j k : Nat) (hk : k < N * N) (e : k = i * N + j) : i < N := by
  cases Nat.lt_or_ge i N with
  | inl h => exact h
  | inr h =>
    obtain ⟨d, hd⟩ := LibNatSub.le_ex h
    have h2 : N * N ≤ k := by rw [e, hd]; lib_nat_le
    exact absurd (Nat.lt_of_lt_of_le hk h2) (Nat.lt_irrefl k)

theorem k_lt (N k r v : Nat) (hv : v < 2 * N * N) (e : v = 2 * k + r) : k < N * N := by
  cases Nat.lt_or_ge k (N * N) with
  | inl h => exact h
  | inr h =>
    obtain ⟨d, hd⟩ := LibNatSub.le_ex h
    have h2 : 2 * N * N ≤ v := by rw [e, hd]; lib_nat_le
    exact absurd (Nat.lt_of_lt_of_le hv h2) (Nat.lt_irrefl v)

theorem pos_of (N v : Nat) (hv : v < 2 * N * N) : 0 < N := by
  cases N with
  | zero => exact absurd hv (Nat.not_lt_zero v)
  | succ n => exact Nat.succ_pos n

/-- **the decomposition of a coordinate variable** -/
theorem var_dec (N v : Nat) (hv : v < 2 * N * N) : ∃ i j r, i < N ∧ j < N ∧ r < 2 ∧ v = 2 * (i * N + j) + r := by
  obtain ⟨k, r, hr, e⟩ := par v
  obtain ⟨i, j, hj, ek⟩ := dm_ex N (pos_of N v hv) k
  have hk := k_lt N k r v hv e
  refine ⟨i, j, r, i_lt N i j k hk ek, hj, hr, ?_⟩
  rw [e, ek]

/-- **the coordinate variable v of the matrix of variables at o** -/
theorem ev_sMatVar (N o : Nat) (ρ : Nat → Q) (v : Nat) (hv : v < 2 * N * N) :
    evP ρ (sMat N (cmVar N o) v) = ρ (o + v) := by
  obtain ⟨i, j, r, hi, hj, hr, e⟩ := var_dec N v hv
  rw [e]
  rcases r with _ | _ | r'
  · show evP ρ (sMat N (cmVar N o) (2 * (i * N + j))) = ρ (o + 2 * (i * N + j))
    rw [SMatLook.look_re N _ i j hi hj]
    exact evP_V ρ _
  · show evP ρ (sMat N (cmVar N o) (2 * (i * N + j) + 1)) = ρ (o + (2 * (i * N + j) + 1))
    rw [SMatLook.look_im N _ i j hi hj]
    show evP ρ (mpV (o + 2 * (i * N + j) + 1)) = _
    rw [evP_V, Nat.add_assoc]
  · exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hr)) (Nat.not_succ_le_zero r')

theorem evMono_on (σ σ' : Nat → Q) : ∀ m : List Nat, (∀ v, v ∈ m → σ v = σ' v) → evMono σ m = evMono σ' m
  | [], _ => rfl
  | v :: m, h => by
    show mulQ (σ v) (evMono σ m) = mulQ (σ' v) (evMono σ' m)
    rw [h v (List.Mem.head _), evMono_on σ σ' m (fun w hw => h w (List.Mem.tail _ hw))]

/-- evaluations agreeing on the variables of p agree on p -/
theorem evP_on (σ σ' : Nat → Q) : ∀ p : MP, (∀ t, t ∈ p → ∀ v, v ∈ t.2 → σ v = σ' v) → evP σ p = evP σ' p
  | [], _ => rfl
  | (c, m) :: r, h => by
    show addQ (mulQ c (evMono σ m)) (evP σ r) = addQ (mulQ c (evMono σ' m)) (evP σ' r)
    rw [evMono_on σ σ' m (h (c, m) (List.Mem.head _)), evP_on σ σ' r (fun t ht => h t (List.Mem.tail _ ht))]

/-- **the matrix of variables at o acts on a first-matrix polynomial as the shift by o** -/
theorem ev_atVar (N o : Nat) (ρ : Nat → Q) (f : MP) (hf : OnlyX N f) :
    evP ρ (atM N (cmVar N o) f) = evP (fun v => ρ (o + v)) f := by
  show evP ρ (subst (sMat N (cmVar N o)) f) = _
  rw [evP_subst]
  exact evP_on _ _ f (fun t ht v hv => ev_sMatVar N o ρ v (Nat.le_of_ble_eq_true (hf t ht v hv)))

end VarDec

#print axioms VarDec.par
#print axioms VarDec.dm_ex
#print axioms VarDec.var_dec
#print axioms VarDec.ev_sMatVar
#print axioms VarDec.evP_on
#print axioms VarDec.ev_atVar
