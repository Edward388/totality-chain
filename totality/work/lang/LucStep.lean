/-
  lang/LucStep — T43, cycle 500: the Lucas step invariant (PhiInv.step_inv with ranks of apparition).

  s = t + 2 with every prime of n·q dividing t (s ≡ 2); this survives s ↦ V_q(s).
    u_mod2      p | t ⇒ (p | U_m(s) ⇔ p | m)              (U_m(2) = m)
    v_mod2      p | t, V_k(s) = t′ + 2 ⇒ p | t′           (V_k(2) = 2)
    lstep_inv   LInv(n, t, F₀), LInv(n, t′, F₁), V_q(s) = t′ + 2, F₁ = F₀·F, n ≥ 2, q | t, primes of n divide t ⇒ LInv(nq, t, F)
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.LucInv
import lang.LucLTE
import lang.PhiInv

namespace Cheb

open FTAChain ZMod

theorem u_emb2 (p t : Nat) (ht : emb (ring p) t = (ring p).zero) : ∀ m,
    emb (ring p) (lu t m).1 = emb (ring p) m ∧ emb (ring p) (lu t m).2 = (ring p).one
  | 0 => ⟨rfl, by show (ring p).add (ring p).zero (ring p).one = _; lib_ring⟩
  | m + 1 => by
    obtain ⟨h0, h1⟩ := u_emb2 p t ht m
    refine ⟨?_, ?_⟩
    · show emb (ring p) ((lu t m).1 + (lu t m).2) = (ring p).add (emb (ring p) m) (ring p).one
      rw [emb_add, h0, h1]
    · show emb (ring p) (t * ((lu t m).1 + (lu t m).2) + (lu t m).2) = _
      rw [emb_add, emb_mul, ht, h1]; lib_ring

theorem u_mod2 (p' t m : Nat) (ht : Dv (p' + 1) t) : Dv (p' + 1) (lu t m).1 ↔ Dv (p' + 1) m := by
  have h := (u_emb2 p' t (emb_dv p' t ht) m).1
  exact ⟨fun hd => dv_of_emb p' m (h ▸ emb_dv p' _ hd), fun hd => dv_of_emb p' _ (h.trans (emb_dv p' m hd))⟩

theorem v_emb2 (p t : Nat) (ht : emb (ring p) t = (ring p).zero) : ∀ k,
    emb (ring p) (cd t k).1 = (ring p).add (ring p).one (ring p).one ∧ emb (ring p) (cd t k).2 = (ring p).zero
  | 0 => ⟨by show (ring p).add ((ring p).add (ring p).zero (ring p).one) (ring p).one = _; lib_ring, ht⟩
  | k + 1 => by
    obtain ⟨h0, h1⟩ := v_emb2 p t ht k
    refine ⟨?_, ?_⟩
    · show emb (ring p) ((cd t k).1 + (cd t k).2) = _
      rw [emb_add, h0, h1]; lib_ring
    · show emb (ring p) (t * ((cd t k).1 + (cd t k).2) + (cd t k).2) = _
      rw [emb_add, emb_mul, ht, h1]; lib_ring

theorem v_mod2 (p' t t' k : Nat) (ht : Dv (p' + 1) t) (hv : (cd t k).1 = t' + 2) : Dv (p' + 1) t' := by
  have h := (v_emb2 p' t (emb_dv p' t ht) k).1
  rw [hv, emb_add] at h
  apply dv_of_emb p' t'
  have e2 : emb (ring p') 2 = (ring p').add (ring p').one (ring p').one := by
    show (ring p').add ((ring p').add (ring p').zero (ring p').one) (ring p').one = _; lib_ring
  rw [e2] at h
  calc emb (ring p') t' = (ring p').add ((ring p').add (emb (ring p') t') ((ring p').add (ring p').one (ring p').one))
        ((ring p').neg ((ring p').add (ring p').one (ring p').one)) := by lib_ring
    _ = _ := by rw [h]; lib_ring

theorem lstep_inv (t t' j n' F0 F1 F : Nat) (hq : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (hv : (cd t (j + 1 + 1)).1 = t' + 2) (hqt : Dv (j + 1 + 1) t)
    (hnt : ∀ l, (∀ d, Dv d (l + 1 + 1) → d = 1 ∨ d = l + 1 + 1) → Dv (l + 1 + 1) (n' + 1 + 1) → Dv (l + 1 + 1) t)
    (hqn : Dv (j + 1 + 1) (n' + 1 + 1) → False)
    (hF0 : 1 ≤ F0) (I0 : LInv (n' + 1 + 1) t F0) (I1 : LInv (n' + 1 + 1) t' F1) (hF : F1 = F0 * F) :
    LInv ((n' + 1 + 1) * (j + 1 + 1)) t F := by
  intro l k hr
  have hn1 : 1 ≤ n' + 1 + 1 := Nat.le_add_left 1 (n' + 1)
  -- r = q is impossible for a prime of rank n (q | t, q ∤ n)
  have hrq_of_rank : IsRank t l (n' + 1 + 1) → l + 1 + 1 = j + 1 + 1 → False := fun hR e => by
    have := (u_mod2 (l + 1) t (n' + 1 + 1) (by rw [e]; exact hqt)).1 hR.1
    rw [e] at this; exact hqn this
  obtain ⟨t'', ht''⟩ := c_ge t (n' + 1 + 1)
  have hsplitA := lu_mul t t' (j + 1 + 1) (n' + 1 + 1) hv
  have hsplitB := lu_mul t t'' (n' + 1 + 1) (j + 1 + 1) ht''
  rw [Nat.mul_comm (j + 1 + 1) (n' + 1 + 1)] at hsplitA
  constructor
  · intro hk
    have hk1 : Dv ((l + 1 + 1) ^ (k + 1)) F1 := by rw [hF]; exact dv_mul_left F0 _ F hk
    obtain ⟨hR1, hg1⟩ := (I1 l k hr).1 hk1
    have hgq : Dv ((l + 1 + 1) ^ (k + 1)) (lu t ((n' + 1 + 1) * (j + 1 + 1))).1 := by
      rw [hsplitA]; exact dv_mul_left _ _ _ hg1
    -- r ∤ U_q(s)
    have hrU : Dv (l + 1 + 1) (lu t (j + 1 + 1)).1 → False := fun h => by
      have hrr : Dv (l + 1 + 1) (n' + 1 + 1) := by
        rcases dv_dec (l + 1) (n' + 1 + 1) with e | e
        · exact e
        · exact absurd (dv_trans _ _ _ ⟨(l + 1 + 1) ^ k, rfl⟩ hg1) (luc_ndv t t' l (j + 1 + 1) (n' + 1 + 1) h hv e)
      have hrt := hnt l hr hrr
      have hrqd := (u_mod2 (l + 1) t (j + 1 + 1) hrt).1 h
      rcases hq _ hrqd with e | e
      · exact Nat.noConfusion (Nat.succ.inj e)
      · rw [e] at hrr; exact hqn hrr
    rcases rankV_of t t' l j (n' + 1 + 1) hr hq hv hrU hn1 hR1 with hR | hR
    · exfalso
      obtain ⟨v, m, hvm, hm⟩ := Val.split l F0 F0 (Nat.le_refl F0) hF0
      obtain ⟨c, hc⟩ := hk
      have hv1 : Dv ((l + 1 + 1) ^ (v + 1)) F1 := ⟨m * c * (l + 1 + 1) ^ k, by
        rw [hF, hvm, hc]
        show (l + 1 + 1) ^ v * m * (c * ((l + 1 + 1) ^ k * (l + 1 + 1))) = m * c * (l + 1 + 1) ^ k * ((l + 1 + 1) ^ v * (l + 1 + 1))
        generalize (l + 1 + 1) ^ v = A; generalize (l + 1 + 1) ^ k = B; lib_nat⟩
      obtain ⟨_, hgv⟩ := (I1 l v hr).1 hv1
      have hgv2 : Dv ((l + 1 + 1) ^ (v + 1)) ((lu t'' (j + 1 + 1)).1 * (lu t (n' + 1 + 1)).1) := by
        rw [Nat.mul_comm, ← hsplitB, hsplitA]; exact dv_mul_left _ _ _ hgv
      have hnr : Dv (l + 1 + 1) (j + 1 + 1) → False := fun hd => by
        rcases hq _ hd with e | e
        · exact Nat.noConfusion (Nat.succ.inj e)
        · exact hrq_of_rank hR e
      have hc2 := luc_ndv t t'' l (n' + 1 + 1) (j + 1 + 1) hR.1 ht'' hnr
      have hgv3 := Val.ppow_cancel l _ hr hc2 (v + 1) _ hgv2
      have hF0v := (I0 l v hr).2 ⟨hR, hgv3⟩
      rw [hvm] at hF0v
      exact hm (PhiInv.ppow_strip l m v hF0v)
    · exact ⟨hR, hgq⟩
  · intro ⟨hR, hg⟩
    have hrU : Dv (l + 1 + 1) (lu t (j + 1 + 1)).1 → False := fun h => by
      obtain ⟨c, hc⟩ := hR.2 _ h
      exact PhiInv.no_one c n' (mul_cancel (j + 1) 1 (c * (n' + 1 + 1)) (by
        calc (j + 1 + 1) * 1 = c * ((n' + 1 + 1) * (j + 1 + 1)) := by rw [← hc]; lib_nat
          _ = _ := by lib_nat))
    rw [hsplitA] at hg
    have hg2 := Val.ppow_cancel l _ hr hrU (k + 1) _ hg
    have hR1 : IsRank t' l (n' + 1 + 1) := by
      refine ⟨dv_trans _ _ _ ⟨(l + 1 + 1) ^ k, rfl⟩ hg2, fun m hm => ?_⟩
      obtain ⟨c, hc⟩ := hR.2 _ ((dvW_iff t t' l j hr hv hrU m).1 hm)
      exact ⟨c, mul_cancel (j + 1) _ _ (hc.trans (by lib_nat))⟩
    have hF1 := (I1 l k hr).2 ⟨hR1, hg2⟩
    have hnF0 : Dv (l + 1 + 1) F0 → False := fun h => by
      have h' : Dv ((l + 1 + 1) ^ (0 + 1)) F0 := by rw [show (l + 1 + 1) ^ (0 + 1) = l + 1 + 1 from Val.pow1 _]; exact h
      obtain ⟨hRn, _⟩ := (I0 l 0 hr).1 h'
      have e := rank_uniq t l _ _ hn1 (Nat.le_trans hn1 (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm)
        (Nat.mul_le_mul_left _ (Nat.le_add_left 1 (j + 1))))) hRn hR
      exact PhiInv.no_one 1 j (mul_cancel (n' + 1) 1 (1 * (j + 1 + 1)) (by
        calc (n' + 1 + 1) * 1 = (n' + 1 + 1) * (j + 1 + 1) := by rw [← e]; exact Nat.mul_one _
          _ = _ := by lib_nat))
    rw [hF] at hF1
    exact Val.ppow_cancel l F0 hr hnF0 (k + 1) F hF1

end Cheb

#print axioms Cheb.u_emb2
#print axioms Cheb.u_mod2
#print axioms Cheb.v_emb2
#print axioms Cheb.v_mod2
#print axioms Cheb.lstep_inv
