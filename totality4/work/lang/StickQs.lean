/-
  lang/StickQs — T49 (O3') (v3), concrete exponents: **qs = [(d, ℓ − 1 − d, d − 1) : d = 1..h]**, ℓ = kk + 2 = 2h + 1,
  and the valuation of σ_(−1)B at every P_e is at least e − 1:
    qsL         the list, built with two counters (no subtraction)
    mem_qsL     (d, j_d, d − 1) ∈ qsL with j_d + (d − 1) constant
    sums_qsL    every entry has a_d + b_d = ℓ − 2                       (StickBB.Sums)
    le_fexp     a flagged entry's exponent is at most fexp
    mem_ees     both factors of an entry occur in BbarVal.ees
    neg_mk      (−1)·d = e in 𝔽_ℓ when d + e = ℓ
    val_lower   e ∈ Fs(norm list) and fexp(ees) = (e − 1) + r     (d = e if e ≤ h, d = ℓ − e otherwise)
  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import lang.BbarVal
import lib.Semi

namespace StickQs

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing

variable (kk : Nat)

/-- entries (d, j, d − 1) for d = i + 1, …, i + c, with j decreasing. -/
def qsL : Nat → Nat → Nat → List (Zp (kk + 1) × Nat × Nat)
  | _, _, 0 => []
  | i, j, c + 1 => (mk (kk + 1) (i + 1), j, i) :: qsL (i + 1) (Nat.pred j) c

theorem mem_qsL : ∀ c i j t, c ≤ j → t < c →
    ∃ jj, (mk (kk + 1) (i + 1 + t), jj, i + t) ∈ qsL kk i j c ∧ jj + (i + t) = j + i
  | 0, _, _, _, _, ht => absurd ht (Nat.not_lt_zero _)
  | c + 1, i, j, 0, _, _ => ⟨j, List.Mem.head _, rfl⟩
  | c + 1, i, 0, t + 1, hc, _ => absurd hc (Nat.not_succ_le_zero c)
  | c + 1, i, j' + 1, t + 1, hc, ht => by
    obtain ⟨jj, hm, he⟩ := mem_qsL c (i + 1) j' t (Nat.le_of_succ_le_succ hc) (Nat.lt_of_succ_lt_succ ht)
    refine ⟨jj, ?_, ?_⟩
    · have e1 : i + 1 + (t + 1) = i + 1 + 1 + t := by lib_nat
      have e2 : i + (t + 1) = i + 1 + t := by lib_nat
      rw [e1, e2]
      exact List.Mem.tail _ hm
    · have e2 : i + (t + 1) = i + 1 + t := by lib_nat
      rw [e2, he]
      lib_nat

theorem sums_qsL : ∀ c i j, c ≤ j → i + j = kk → StickBB.Sums (kk + 1) kk (qsL kk i j c)
  | 0, _, _, _, _ => True.intro
  | c + 1, _, 0, hc, _ => absurd hc (Nat.not_succ_le_zero c)
  | c + 1, i, j' + 1, hc, hs =>
    And.intro ((Nat.add_comm (j' + 1) i).trans hs)
      (sums_qsL c (i + 1) j' (Nat.le_of_succ_le_succ hc) ((show i + 1 + j' = i + (j' + 1) by lib_nat).trans hs))

theorem le_fexp {R : Type} (x : R) (n : Nat) : ∀ es : List (R × Nat × Bool), (x, n, true) ∈ es → n ≤ ProdVal.fexp es
  | [], h => nomatch h
  | _ :: es, h => by
    cases h with
    | head =>
      show n ≤ (if true = true then n else 0) + ProdVal.fexp es
      rw [ite_pos' _ _ rfl]
      exact Nat.le_add_right n _
    | tail _ h' => exact Nat.le_trans (le_fexp x n es h') (Nat.le_add_left _ _)

theorem mem_ees (M : Nat) (α : V Int (kk + 1 + 1)) (e0 : Zp (kk + 1)) (z' : Zp M) :
    ∀ qs : List (Zp (kk + 1) × Nat × Nat), ∀ q, q ∈ qs →
      (ConjUnit.Y M (kk + 1) z' α ((ring (kk + 1)).mul (StickBB.e (kk + 1)) q.1), q.2.1,
          decide ((ring (kk + 1)).mul (StickBB.e (kk + 1)) q.1 = e0)) ∈ BbarVal.ees M (kk + 1) α e0 z' qs ∧
        (ConjUnit.Y M (kk + 1) z' α q.1, q.2.2, decide (q.1 = e0)) ∈ BbarVal.ees M (kk + 1) α e0 z' qs
  | [], _, h => nomatch h
  | _ :: qs, q, h => by
    cases h with
    | head => exact ⟨List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩
    | tail _ h' =>
      obtain ⟨h1, h2⟩ := mem_ees M α e0 z' qs q h'
      exact ⟨List.Mem.tail _ (List.Mem.tail _ h1), List.Mem.tail _ (List.Mem.tail _ h2)⟩

/-- **(−1)·d = e in 𝔽_ℓ** when d + e = ℓ (d = d' + 1). -/
theorem neg_mk (d' e : Nat) (hd : d' + 1 < kk + 1 + 1) (hed : e + d' = kk + 1) :
    (ring (kk + 1)).mul (StickBB.e (kk + 1)) (mk (kk + 1) (d' + 1)) = mk (kk + 1) e := Subtype.ext (by
  show md (kk + 1) (md (kk + 1) ((kk + 1) * md (kk + 1) 1) * md (kk + 1) (d' + 1)) = md (kk + 1) e
  have h1 : 1 < kk + 1 + 1 := Nat.succ_lt_succ (Nat.zero_lt_succ kk)
  rw [md_small (kk + 1) 1 h1, Nat.mul_one, md_small (kk + 1) (kk + 1) (Nat.lt_succ_self _),
    md_small (kk + 1) (d' + 1) hd]
  have e1 : (kk + 1) * (d' + 1) = e + d' * (kk + 1 + 1) := by rw [← hed]; lib_nat
  rw [e1, md_add_mul])

theorem lt_of_nle : ∀ a b : Nat, ¬ a ≤ b → b < a
  | 0, b, h => absurd (Nat.zero_le b) h
  | _ + 1, 0, _ => Nat.zero_lt_succ _
  | a + 1, b + 1, h => Nat.succ_lt_succ (lt_of_nle a b (fun h' => h (Nat.succ_le_succ h')))

theorem le_of_add_le_right (a c : Nat) : ∀ b, a + b ≤ c + b → a ≤ c
  | 0, h => h
  | b + 1, h => le_of_add_le_right a c b (Nat.le_of_succ_le_succ h)

theorem add_cancel_right (a c : Nat) : ∀ b, a + b = c + b → a = c
  | 0, h => h
  | b + 1, h => add_cancel_right a c b (Nat.succ.inj h)

/-- **v_(P_e)(σ_(−1)B) ≥ e − 1** for qs = qsL 0 kk h, and e lies in the conjugation list of the norm. -/
theorem val_lower (h : Nat) (hh : kk + 1 = h + h) (h1 : 1 ≤ h) (M : Nat) (α : V Int (kk + 1 + 1)) (z' : Zp M)
    (iv : Zp (kk + 1) → Zp (kk + 1)) (e' : Nat) (he1 : e' + 1 ≤ kk + 1) :
    mk (kk + 1) (e' + 1) ∈ ConjUnit.Fs (kk + 1) (BbarVal.nlist (kk + 1) iv (qsL kk 0 kk h)) ∧
      ∃ r, ProdVal.fexp (BbarVal.ees M (kk + 1) α (mk (kk + 1) (e' + 1)) z' (qsL kk 0 kk h)) = e' + r := by
  have hhk : h ≤ kk := Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add_left h1 h) (Nat.le_of_eq hh.symm))
  by_cases hA : e' + 1 ≤ h
  · obtain ⟨jj, hm, _⟩ := mem_qsL kk h 0 kk e' hhk hA
    have e1 : 0 + 1 + e' = e' + 1 := by lib_nat
    have e2 : 0 + e' = e' := by lib_nat
    rw [e1, e2] at hm
    refine ⟨(BbarVal.idx_mem (kk + 1) iv _ _ hm).1, ?_⟩
    have hmem := (mem_ees kk M α (mk (kk + 1) (e' + 1)) z' _ _ hm).2
    rw [show decide ((mk (kk + 1) (e' + 1), jj, e').1 = mk (kk + 1) (e' + 1)) = true from decide_eq_true rfl] at hmem
    obtain ⟨r, hr⟩ := SymProdZ.le_ex (le_fexp _ _ _ hmem)
    exact ⟨r, hr.symm⟩
  · have hB : h ≤ e' := Nat.le_of_succ_le_succ (lt_of_nle _ _ hA)
    obtain ⟨t, het⟩ := SymProdZ.le_ex (Nat.le_of_succ_le_succ he1)
    have hs : t + 1 + e' = h + h := ((show t + 1 + e' = e' + t + 1 by lib_nat).trans (congrArg (· + 1) het)).trans hh
    have ht : t < h := le_of_add_le_right _ _ _ (Nat.le_trans (Nat.le_of_eq hs) (Nat.add_le_add_left hB h))
    obtain ⟨jj, hm, hj⟩ := mem_qsL kk h 0 kk t hhk ht
    have e1 : 0 + 1 + t = t + 1 := by lib_nat
    have e2 : 0 + t = t := by lib_nat
    rw [e1, e2] at hm
    rw [e2] at hj
    have hjj : jj = e' := add_cancel_right _ _ _ (hj.trans ((show kk + 0 = kk by lib_nat).trans het.symm))
    have hneg : (ring (kk + 1)).mul (StickBB.e (kk + 1)) (mk (kk + 1) (t + 1)) = mk (kk + 1) (e' + 1) :=
      neg_mk kk t (e' + 1) (Nat.succ_lt_succ (Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le ht hhk)))
        ((show e' + 1 + t = e' + t + 1 by lib_nat).trans (congrArg (· + 1) het))
    have hfs := (BbarVal.idx_mem (kk + 1) iv _ _ hm).2
    rw [show ((mk (kk + 1) (t + 1), jj, t) : Zp (kk + 1) × Nat × Nat).1 = mk (kk + 1) (t + 1) from rfl, hneg] at hfs
    refine ⟨hfs, ?_⟩
    have hmem := (mem_ees kk M α (mk (kk + 1) (e' + 1)) z' _ _ hm).1
    rw [show ((mk (kk + 1) (t + 1), jj, t) : Zp (kk + 1) × Nat × Nat).1 = mk (kk + 1) (t + 1) from rfl, hneg,
      show ((mk (kk + 1) (t + 1), jj, t) : Zp (kk + 1) × Nat × Nat).2.1 = jj from rfl, hjj,
      show decide (mk (kk + 1) (e' + 1) = mk (kk + 1) (e' + 1)) = true from decide_eq_true rfl] at hmem
    obtain ⟨r, hr⟩ := SymProdZ.le_ex (le_fexp _ _ _ hmem)
    exact ⟨r, hr.symm⟩

end StickQs

#print axioms StickQs.mem_qsL
#print axioms StickQs.sums_qsL
#print axioms StickQs.le_fexp
#print axioms StickQs.mem_ees
#print axioms StickQs.neg_mk
#print axioms StickQs.lt_of_nle
#print axioms StickQs.le_of_add_le_right
#print axioms StickQs.add_cancel_right
#print axioms StickQs.val_lower
