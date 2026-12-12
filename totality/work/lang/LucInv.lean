/-
  lang/LucInv — T43, cycle 499: the Lucas invariant (PhiInv with U_n(s), V_q(s) and ranks of apparition).

  LInv(n, t, F) :⇔ for every prime r and k ≥ 1:  r^k | F ⇔ (rank_r(s) = n ∧ r^k | U_n(s)),   s = t + 2.
    rank_uniq   two ranks of the same r are equal
    linv_base   q prime ⇒ LInv(q, t, U_q(s))
    lstep_dv    LInv(n, t, F₀), LInv(n, t′, F₁), V_q(s) = t′ + 2, q prime, q ∤ n ⇒ F₀ | F₁
  Unlike PhiInv no hypothesis q | y is needed: rank 1 never occurs (U_1 = 1).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.LucRankV
import lang.ChebPowInf
import lang.Val

namespace Cheb

open FTAChain

def LInv (n t F : Nat) : Prop :=
  ∀ l k, (∀ d, Dv d (l + 1 + 1) → d = 1 ∨ d = l + 1 + 1) →
    (Dv ((l + 1 + 1) ^ (k + 1)) F ↔ (IsRank t l n ∧ Dv ((l + 1 + 1) ^ (k + 1)) (lu t n).1))

theorem rank_uniq (t l a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) (hA : IsRank t l a) (hB : IsRank t l b) : a = b :=
  dv_eq a b ha hb (hA.2 _ hB.1) (hB.2 _ hA.1)

theorem linv_base (t j : Nat) (hq : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) :
    LInv (j + 1 + 1) t (lu t (j + 1 + 1)).1 := fun l k hl =>
  ⟨fun h => ⟨rank_prime t l j hl hq (dv_trans _ _ _ ⟨(l + 1 + 1) ^ k, rfl⟩ h), h⟩, fun h => h.2⟩

theorem lstep_dv (t t' j n F0 F1 : Nat) (hq : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (hv : (cd t (j + 1 + 1)).1 = t' + 2) (hqn : Dv (j + 1 + 1) n → False) (hn : 1 ≤ n) (hF0 : 1 ≤ F0)
    (I0 : LInv n t F0) (I1 : LInv n t' F1) : Dv F0 F1 := by
  refine Val.dv_of_local F0 F0 F1 (Nat.le_refl F0) hF0 (fun l k hr hk => ?_)
  match k, hk with
  | 0, _ => exact ⟨F1, (Nat.mul_one F1).symm⟩
  | k + 1, hk =>
    obtain ⟨hR, hg⟩ := (I0 l k hr).1 hk
    have hrq : Dv (l + 1 + 1) (lu t (j + 1 + 1)).1 → False := fun h => by
      have e := rank_uniq t l n (j + 1 + 1) hn (Nat.le_add_left 1 (j + 1)) hR (rank_prime t l j hr hq h)
      exact hqn ⟨1, by rw [e]; lib_nat⟩
    have hR1 := rankV_pow t t' l j n hr hq hv hrq hn hqn hR
    obtain ⟨t'', ht''⟩ := c_ge t n
    have hsplit1 := lu_mul t t' (j + 1 + 1) n hv
    have hsplit2 := lu_mul t t'' n (j + 1 + 1) ht''
    have hg2 : Dv ((l + 1 + 1) ^ (k + 1)) ((lu t (j + 1 + 1)).1 * (lu t' n).1) := by
      rw [← hsplit1, Nat.mul_comm, hsplit2]
      exact dv_trans _ _ _ hg ⟨(lu t'' (j + 1 + 1)).1, Nat.mul_comm _ _⟩
    have hg3 := Val.ppow_cancel l _ hr hrq (k + 1) _ hg2
    exact (I1 l k hr).2 ⟨hR1, hg3⟩

end Cheb

#print axioms Cheb.rank_uniq
#print axioms Cheb.linv_base
#print axioms Cheb.lstep_dv
