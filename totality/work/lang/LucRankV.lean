/-
  lang/LucRankV — T43, cycle 497: the rank of apparition under s ↦ V_q(s) (Lucas analogues of OrdQ.ord_pow, ord_of_pow).

  q prime, V_q(s) = t' + 2 (so U_{qm}(s) = U_q(s)·U_m(t' + 2), LucMul.lu_mul), r prime, r ∤ U_q(s).
    dv_eq         a | b, b | a, a, b ≥ 1 ⇒ a = b
    dvW_iff       r | U_m(V_q) ⇔ r | U_{qm}(s)
    rankV_pow     rank_r(s) = n, q ∤ n ⇒ rank_r(V_q(s)) = n
    rankV_of      rank_r(V_q(s)) = n ⇒ rank_r(s) = n or nq
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.LucRankEx
import lang.OrdQ

namespace Cheb

open FTAChain

theorem dv_eq (a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) (h1 : Dv a b) (h2 : Dv b a) : a = b := by
  obtain ⟨a', ha'⟩ := le_dest2 1 a ha
  obtain ⟨b', hb'⟩ := le_dest2 1 b hb
  rw [← ha', ← hb'] at h1 h2 ⊢
  exact le_antisym' _ _ (dv_le _ b' h1) (dv_le _ a' h2)

theorem dvW_iff (t t' l j : Nat) (hl : ∀ e, Dv e (l + 1 + 1) → e = 1 ∨ e = l + 1 + 1)
    (hv : (cd t (j + 1 + 1)).1 = t' + 2) (hrq : Dv (l + 1 + 1) (lu t (j + 1 + 1)).1 → False) (m : Nat) :
    Dv (l + 1 + 1) (lu t' m).1 ↔ Dv (l + 1 + 1) (lu t ((j + 1 + 1) * m)).1 := by
  rw [lu_mul t t' (j + 1 + 1) m hv]
  refine ⟨fun h => dv_mul_left _ _ _ h, fun h => ?_⟩
  match hU : (lu t (j + 1 + 1)).1, h with
  | 0, _ => exact absurd ⟨0, hU.trans (Nat.zero_mul _).symm⟩ hrq
  | u + 1, h =>
    rcases euclid_core l u _ hl h with e | e
    · exact absurd (show Dv (l + 1 + 1) (lu t (j + 1 + 1)).1 by rw [hU]; exact e) hrq
    · exact e

theorem rankV_pow (t t' l j n : Nat) (hl : ∀ e, Dv e (l + 1 + 1) → e = 1 ∨ e = l + 1 + 1)
    (hq : ∀ e, Dv e (j + 1 + 1) → e = 1 ∨ e = j + 1 + 1)
    (hv : (cd t (j + 1 + 1)).1 = t' + 2) (hrq : Dv (l + 1 + 1) (lu t (j + 1 + 1)).1 → False)
    (hn : 1 ≤ n) (hqn : Dv (j + 1 + 1) n → False) (hR : IsRank t l n) : IsRank t' l n := by
  refine ⟨(dvW_iff t t' l j hl hv hrq n).2 (dv_mulU t l n hl hR.1 (j + 1 + 1)), fun m hm => ?_⟩
  exact OrdQ.coprime_dv n j m hn hq hqn (hR.2 _ ((dvW_iff t t' l j hl hv hrq m).1 hm))

theorem rankV_of (t t' l j n : Nat) (hl : ∀ e, Dv e (l + 1 + 1) → e = 1 ∨ e = l + 1 + 1)
    (hq : ∀ e, Dv e (j + 1 + 1) → e = 1 ∨ e = j + 1 + 1)
    (hv : (cd t (j + 1 + 1)).1 = t' + 2) (hrq : Dv (l + 1 + 1) (lu t (j + 1 + 1)).1 → False)
    (hn : 1 ≤ n) (hR' : IsRank t' l n) : IsRank t l n ∨ IsRank t l (n * (j + 1 + 1)) := by
  have h1 := (dvW_iff t t' l j hl hv hrq n).1 hR'.1
  obtain ⟨n', hn'⟩ := le_dest2 1 n hn
  have hqn1 : 1 ≤ (j + 1 + 1) * n := Nat.mul_le_mul (Nat.le_add_left 1 (j + 1)) hn
  obtain ⟨N, hN⟩ := le_dest2 1 _ hqn1
  rw [← hN] at h1
  obtain ⟨d, hR⟩ := rank_exists t l N hl h1
  -- E(m): n | m ⇔ d + 1 | q·m
  have E1 : ∀ m, Dv n m → Dv (d + 1) ((j + 1 + 1) * m) := fun m h => by
    obtain ⟨c, hc⟩ := h
    have := dv_mulU t' l n hl hR'.1 c
    rw [← hc] at this
    exact hR.2 _ ((dvW_iff t t' l j hl hv hrq m).1 this)
  have E2 : ∀ m, Dv (d + 1) ((j + 1 + 1) * m) → Dv n m := fun m h => by
    obtain ⟨c, hc⟩ := h
    have := dv_mulU t l (d + 1) hl hR.1 c
    rw [← hc] at this
    exact hR'.2 _ ((dvW_iff t t' l j hl hv hrq m).2 this)
  rcases dv_dec (j + 1) (d + 1) with hqd | hqd
  · obtain ⟨e, he⟩ := hqd
    have he1 : 1 ≤ e := by
      match e, he with
      | 0, he => rw [Nat.zero_mul] at he; exact absurd he (fun h => Nat.noConfusion h)
      | e + 1, _ => exact Nat.le_add_left 1 e
    have hen : Dv e n := by
      obtain ⟨c, hc⟩ := E1 n ⟨1, (Nat.one_mul n).symm⟩
      rw [he] at hc
      refine ⟨c, Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ (j + 1)) ?_⟩
      rw [hc]; lib_nat
    have hne : Dv n e := E2 e ⟨1, by rw [he]; lib_nat⟩
    have hen' := dv_eq e n he1 hn hen hne
    refine Or.inr ?_
    rw [← hen', ← he]; exact hR
  · have h2 : Dv (d + 1) n := OrdQ.coprime_dv (d + 1) j n (Nat.le_add_left 1 d) hq hqd (E1 n ⟨1, (Nat.one_mul n).symm⟩)
    have h3 : Dv n (d + 1) := E2 (d + 1) ⟨j + 1 + 1, rfl⟩
    refine Or.inl ?_
    rw [← dv_eq (d + 1) n (Nat.le_add_left 1 d) hn h2 h3]; exact hR

end Cheb

#print axioms Cheb.dv_eq
#print axioms Cheb.dvW_iff
#print axioms Cheb.rankV_pow
#print axioms Cheb.rankV_of
