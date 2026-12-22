import lib.acc.AccSpare
import lib.acc.AccACLin
import lib.acc.AccSumQ
/-
  lib/acc/AccACLinQ.lean — T46 shared library, P vs NP cell 5' (round 363, walls W53/W58: MOD_q, AND/OR gates).
  One segment, fixed literals and spare ones. For q = Q + 1 with 6 ≢ 0 (mod q) and a fixed-literal list K: masks
  m1, m2 on the first L bits for the forms extended by the indicators of K (AccSignFix.ext; equal sums force m1, m2 to
  agree at fixed positions), the points pt m1 m2 / pt m2 m1 (signed part m2 ∖ m1 resp. m1 ∖ m2, fixed values on K, the
  first c free positions after the segment set to 1, AccSpare) agree with K, have equal forms mod 6, and c is chosen so
  that the first count is ≡ 0 and the second is not (lin_fixQ). With the greedy kill of AccACLin: a circuit of S
  MOD_6 and AND/OR gates (any depth, any fan-in) computing MOD_q on n bits has n < 12 (2 S + 1) + Q + S (ac_linQ).
    nthB_ge, sw_trunc, E2, base, pt, E2_symm, E2_hi, pt_agr, pt_form, base_split, cntF_mono, lin_fixQ, ac_linQ
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccACLinQ
open LibMod
open LibAccMod2Affine (sw sw_congr)
open LibAccSumMask (sumM cntM)
open LibAccSegSum (sw_coef vl len_vl nthB sumM_sw cntM_sw sw4id bal6)
open LibAccGenBlocks (add6)
open LibAccSignFix (memK cK ext ext_hi ext_lo sw_ind ind6)
open LibAccSignQ (sw_add)
open LibAccSpare (cntF spare spare_cnt sw_cond free_ge)
open LibAccKillT (sw_allF)
open LibAccACLin (AG vecA ComputesAC kl len_kl Agr vecA_eq formG)
open LibAccSignLinN (key12 pw_le_exp)

theorem nthB_ge : ∀ (m : List Bool) (t : Nat), m.length ≤ t → nthB m t = false
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: m, t + 1, h => nthB_ge m t (Nat.le_of_succ_le_succ h)

theorem sw_trunc (a : Nat → Nat) (y : Nat → Bool) (L n : Nat) (h : L ≤ n) (hy : ∀ t, L ≤ t → y t = false) :
    sw a y n = sw a y L := by
  match Nat.le.dest h with
  | ⟨k, hk⟩ =>
    rw [← hk, sw_add, sw_allF _ _ k (fun t _ => hy (L + t) (Nat.le_add_right L t)), Nat.add_zero]

def E2 (m1 m2 : List Bool) (j : Nat) : Bool := xor (nthB m1 j) (nthB m2 j)

def base (K : List (Prod Nat Bool)) (L c j : Nat) : Bool := cond (memK K j) (cK K j) (spare K L c j)

/-- the cube point: m2 ∖ m1 on the signed part, fixed and spare values elsewhere. -/
def pt (m1 m2 : List Bool) (K : List (Prod Nat Bool)) (L c j : Nat) : Bool :=
  cond (E2 m1 m2 j) (nthB m2 j) (base K L c j)

theorem E2_symm (m1 m2 : List Bool) (j : Nat) : E2 m2 m1 j = E2 m1 m2 j := by
  show xor (nthB m2 j) (nthB m1 j) = xor (nthB m1 j) (nthB m2 j)
  cases nthB m1 j <;> cases nthB m2 j <;> rfl

theorem E2_hi (m1 m2 : List Bool) (L : Nat) (l1 : m1.length = L) (l2 : m2.length = L) (j : Nat) (h : L ≤ j) :
    E2 m1 m2 j = false := by
  show xor (nthB m1 j) (nthB m2 j) = false
  rw [nthB_ge m1 j (l1 ▸ h), nthB_ge m2 j (l2 ▸ h)]; rfl

theorem pt_agr (m1 m2 : List Bool) (K : List (Prod Nat Bool)) (L c j : Nat) (hm : memK K j = true)
    (he : E2 m1 m2 j = false) : pt m1 m2 K L c j = cK K j := by
  show cond (E2 m1 m2 j) (nthB m2 j) (cond (memK K j) (cK K j) (spare K L c j)) = cK K j
  rw [he, hm]; rfl

theorem pt_form (m1 m2 : List Bool) (K : List (Prod Nat Bool)) (L c : Nat) (a : Nat → Nat) (n : Nat) :
    sw a (pt m1 m2 K L c) n = sw a (fun j => nthB m2 j && !nthB m1 j) n + sw a (fun j => !E2 m1 m2 j && base K L c j) n := by
  show sw a (fun j => cond (E2 m1 m2 j) (nthB m2 j) (base K L c j)) n = _
  rw [sw_cond a (E2 m1 m2) (fun j => nthB m2 j) (base K L c) n,
    sw_congr a (fun j => E2 m1 m2 j && nthB m2 j) (fun j => nthB m2 j && !nthB m1 j) n (fun t _ => by
      show (xor (nthB m1 t) (nthB m2 t) && nthB m2 t) = (nthB m2 t && !nthB m1 t)
      cases nthB m1 t <;> cases nthB m2 t <;> rfl)]

theorem base_split (m1 m2 : List Bool) (K : List (Prod Nat Bool)) (L c n : Nat) (l1 : m1.length = L) (l2 : m2.length = L) :
    sw (fun _ => 1) (fun j => !E2 m1 m2 j && base K L c j) n
      = sw (fun _ => 1) (fun j => memK K j && (!E2 m1 m2 j && cK K j)) n + sw (fun _ => 1) (spare K L c) n := by
  rw [sw_congr _ (fun j => !E2 m1 m2 j && base K L c j)
      (fun j => cond (memK K j) (!E2 m1 m2 j && cK K j) (!E2 m1 m2 j && spare K L c j)) n (fun t _ => by
        show (!E2 m1 m2 t && cond (memK K t) (cK K t) (spare K L c t)) = _
        cases memK K t <;> rfl),
    sw_cond]
  apply congrArg
  apply sw_congr
  intro t _
  show (!memK K t && (!E2 m1 m2 t && spare K L c t)) = spare K L c t
  cases hs : spare K L c t
  · cases memK K t <;> cases E2 m1 m2 t <;> rfl
  · have h1 : (Nat.ble L t && !memK K t && Nat.blt (cntF K L t) c) = true := hs
    cases hm : memK K t
    · have hl : Nat.ble L t = true := by
        cases q : Nat.ble L t
        · rw [q] at h1
          have z : (false && !memK K t && Nat.blt (cntF K L t) c) = false := rfl
          rw [z] at h1; exact absurd h1 (by decide)
        · rfl
      rw [E2_hi m1 m2 L l1 l2 t (Nat.le_of_ble_eq_true hl)]; rfl
    · rw [hm] at h1
      have z : (Nat.ble L t && !true && Nat.blt (cntF K L t) c) = false := by cases Nat.ble L t <;> rfl
      rw [z] at h1; exact absurd h1 (by decide)

theorem cntF_mono (K : List (Prod Nat Bool)) (L n : Nat) : ∀ k, cntF K L n ≤ cntF K L (n + k)
  | 0 => Nat.le_refl _
  | k + 1 => Nat.le_trans (cntF_mono K L n k) (Nat.le_add_right _ _)

/-- **MOD_q with fixed literals: no output determined by s forms mod 6 on inputs agreeing with K computes MOD_q
  (q = Q + 1, 6 ≢ 0 mod q) on n ≥ L + Q + |K| bits when 6^L · 6^(|K| + s) < 7^L.** -/
theorem lin_fixQ (Q : Nat) (h6 : md (Q + 1) 6 ≠ 0) (K : List (Prod Nat Bool)) (s : Nat) (A : Nat → Nat → Nat)
    (L n : Nat) (hL : 6 ^ L * 6 ^ (K.length + s) < 7 ^ L) (hn : L + (Q + K.length) ≤ n)
    (Out : (Nat → Bool) → Bool) (hcomp : ∀ x, Out x = Nat.beq (md (Q + 1) (sw (fun _ => 1) x n)) 0)
    (hinv : ∀ x y, (∀ j, memK K j = true → x j = cK K j) → (∀ j, memK K j = true → y j = cK K j) →
      (∀ i, i < s → md 6 (sw (A i) x n) = md 6 (sw (A i) y n)) → Out x = Out y) : False := by
  have hq : 0 < Q + 1 := Nat.succ_pos Q
  have hLn : L ≤ n := Nat.le_trans (Nat.le_add_right L _) hn
  have hL' : 6 ^ (vl (K.length + s) (ext K A) 0 L).length * 6 ^ (K.length + s)
      < 7 ^ (vl (K.length + s) (ext K A) 0 L).length := by rw [len_vl]; exact hL
  match LibAccSumQ.two_masks Q h6 (K.length + s) (vl (K.length + s) (ext K A) 0 L) hL' with
  | ⟨m1, m2, l1', l2', hs, hc⟩ =>
    have l1 : m1.length = L := l1'.trans (len_vl _ _ L 0)
    have l2 : m2.length = L := l2'.trans (len_vl _ _ L 0)
    -- fixed positions are outside the signed part
    have killE : ∀ j, memK K j = true → E2 m1 m2 j = false := by
      intro j hm
      match Nat.lt_or_ge j L with
      | .inr l => exact E2_hi m1 m2 L l1 l2 j l
      | .inl l =>
        match ext_lo A j K hm with
        | ⟨k, hk, hext⟩ =>
          have hk' : k < K.length + s := Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)
          have s6 := hs k hk'
          rw [sumM_sw _ (ext K A) k hk' L 0 m1 l1, sumM_sw _ (ext K A) k hk' L 0 m2 l2] at s6
          have co : ∀ t, t < L → ext K A k (0 + t) = cond (Nat.beq t j) 1 0 := by
            intro t _; rw [hext, Nat.zero_add]
          rw [sw_coef _ _ _ L co, sw_coef _ _ _ L co, sw_ind _ _ L l, sw_ind _ _ L l] at s6
          have bb := ind6 _ _ s6
          show xor (nthB m1 j) (nthB m2 j) = false
          rw [bb]; cases nthB m2 j <;> rfl
    -- counts on the segment
    have hc' := hc
    rw [cntM_sw L m1 l1, cntM_sw L m2 l2] at hc'
    have e4 := sw4id (fun _ => 1) (fun t => nthB m1 t) (fun t => nthB m2 t) L
    have tP : sw (fun _ => 1) (fun j => nthB m2 j && !nthB m1 j) n = sw (fun _ => 1) (fun j => nthB m2 j && !nthB m1 j) L :=
      sw_trunc _ _ L n hLn (fun t ht => by rw [nthB_ge m2 t (l2 ▸ ht)]; rfl)
    have tN : sw (fun _ => 1) (fun j => nthB m1 j && !nthB m2 j) n = sw (fun _ => 1) (fun j => nthB m1 j && !nthB m2 j) L :=
      sw_trunc _ _ L n hLn (fun t ht => by rw [nthB_ge m1 t (l1 ▸ ht)]; rfl)
    generalize hP : sw (fun _ => 1) (fun t => nthB m2 t && !nthB m1 t) L = P at e4 tP
    generalize hN : sw (fun _ => 1) (fun t => nthB m1 t && !nthB m2 t) L = N at e4 tN
    generalize hB : sw (fun _ => 1) (fun j => memK K j && (!E2 m1 m2 j && cK K j)) n = B0
    -- spare count
    have hcl : md (Q + 1) (Q * (P + B0)) ≤ Q := Nat.le_of_lt_succ (md_lt hq _)
    have hfree : md (Q + 1) (Q * (P + B0)) ≤ cntF K L n := by
      have f := free_ge K L (Q + K.length)
      have fq : Q ≤ cntF K L (L + (Q + K.length)) := by
        match Nat.lt_or_ge (cntF K L (L + (Q + K.length))) Q with
        | .inr g => exact g
        | .inl g =>
          exact absurd (Nat.lt_of_le_of_lt f (Nat.add_lt_add_right g _)) (Nat.lt_irrefl _)
      match Nat.le.dest hn with
      | ⟨k, hk⟩ => rw [← hk]; exact Nat.le_trans hcl (Nat.le_trans fq (cntF_mono K L _ k))
    have hS := spare_cnt K L (md (Q + 1) (Q * (P + B0))) n hfree
    have B21 : sw (fun _ => 1) (fun j => memK K j && (!E2 m2 m1 j && cK K j)) n = B0 := by
      rw [← hB]; apply sw_congr; intro t _; rw [E2_symm]
    have c0 : sw (fun _ => 1) (pt m1 m2 K L (md (Q + 1) (Q * (P + B0)))) n = P + (B0 + md (Q + 1) (Q * (P + B0))) := by
      rw [pt_form, base_split m1 m2 K L _ n l1 l2, hB, hS, tP]
    have c1 : sw (fun _ => 1) (pt m2 m1 K L (md (Q + 1) (Q * (P + B0)))) n = N + (B0 + md (Q + 1) (Q * (P + B0))) := by
      rw [pt_form, base_split m2 m1 K L _ n l2 l1, B21, hS, tN]
    have h01 := hinv (pt m1 m2 K L (md (Q + 1) (Q * (P + B0)))) (pt m2 m1 K L (md (Q + 1) (Q * (P + B0))))
      (fun j hm => pt_agr m1 m2 K L _ j hm (killE j hm))
      (fun j hm => pt_agr m2 m1 K L _ j hm ((E2_symm m1 m2 j).trans (killE j hm)))
      (fun i hi => by
        rw [pt_form, pt_form]
        have t2 : sw (A i) (fun j => !E2 m2 m1 j && base K L (md (Q + 1) (Q * (P + B0))) j) n
            = sw (A i) (fun j => !E2 m1 m2 j && base K L (md (Q + 1) (Q * (P + B0))) j) n := by
          apply sw_congr; intro t _; rw [E2_symm]
        rw [t2]
        apply add6 _ _ _ _ _ rfl
        have s6 := hs (K.length + i) (Nat.add_lt_add_left hi _)
        rw [sumM_sw _ (ext K A) _ (Nat.add_lt_add_left hi _) L 0 m1 l1,
          sumM_sw _ (ext K A) _ (Nat.add_lt_add_left hi _) L 0 m2 l2] at s6
        have b := bal6 _ _ _ L s6
        rw [sw_coef (fun t => ext K A (K.length + i) (0 + t)) (A i) _ L (fun t _ => by rw [Nat.zero_add, ext_hi]),
          sw_coef (fun t => ext K A (K.length + i) (0 + t)) (A i) _ L (fun t _ => by rw [Nat.zero_add, ext_hi])] at b
        rw [sw_trunc _ _ L n hLn (fun t ht => by rw [nthB_ge m2 t (l2 ▸ ht)]; rfl),
          sw_trunc _ _ L n hLn (fun t ht => by rw [nthB_ge m1 t (l1 ▸ ht)]; rfl)]
        exact b)
    rw [hcomp, hcomp, c0, c1] at h01
    have z0 : md (Q + 1) (P + (B0 + md (Q + 1) (Q * (P + B0)))) = 0 := by
      rw [show P + (B0 + md (Q + 1) (Q * (P + B0))) = (P + B0) + md (Q + 1) (Q * (P + B0)) by lib_nat,
        md_add_r hq, show P + B0 + Q * (P + B0) = 0 + (Q + 1) * (P + B0) by lib_nat, md_add_mul hq]
      exact md_of_lt hq hq
    rw [z0] at h01
    have nz : md (Q + 1) (N + (B0 + md (Q + 1) (Q * (P + B0)))) ≠ 0 := by
      intro z
      apply hc'
      have e5 : sw (fun _ => 1) (fun t => nthB m1 t) L + (P + (B0 + md (Q + 1) (Q * (P + B0))))
          = (N + (B0 + md (Q + 1) (Q * (P + B0)))) + sw (fun _ => 1) (fun t => nthB m2 t) L := by
        generalize sw (fun _ => 1) (fun t => nthB m1 t) L = C1 at e4 ⊢
        generalize sw (fun _ => 1) (fun t => nthB m2 t) L = C2 at e4 ⊢
        generalize B0 + md (Q + 1) (Q * (P + B0)) = c
        rw [show C1 + (P + c) = (C1 + P) + c by lib_nat, e4]; lib_nat
      calc md (Q + 1) (sw (fun _ => 1) (fun t => nthB m1 t) L)
          = md (Q + 1) (sw (fun _ => 1) (fun t => nthB m1 t) L + md (Q + 1) (P + (B0 + md (Q + 1) (Q * (P + B0))))) := by
            rw [z0]; rfl
        _ = md (Q + 1) (sw (fun _ => 1) (fun t => nthB m1 t) L + (P + (B0 + md (Q + 1) (Q * (P + B0))))) := md_add_r hq _ _
        _ = md (Q + 1) ((N + (B0 + md (Q + 1) (Q * (P + B0)))) + sw (fun _ => 1) (fun t => nthB m2 t) L) := by rw [e5]
        _ = md (Q + 1) (md (Q + 1) (N + (B0 + md (Q + 1) (Q * (P + B0)))) + sw (fun _ => 1) (fun t => nthB m2 t) L) :=
            (md_add_l hq _ _).symm
        _ = md (Q + 1) (sw (fun _ => 1) (fun t => nthB m2 t) L) := by rw [z, Nat.zero_add]
    cases q : Nat.beq (md (Q + 1) (N + (B0 + md (Q + 1) (Q * (P + B0))))) 0
    · rw [q] at h01; exact absurd h01 (by decide)
    · exact nz (beq_true q)

/-- MOD_q computed by a circuit of MOD_6 and AND/OR gates. -/
def ComputesACQ (Q n : Nat) (C : Nat → AG) (S o : Nat) : Prop :=
  ∀ x : Nat → Bool, vecA n x C S o = cond (Nat.beq (md (Q + 1) (sw (fun _ => 1) x n)) 0) 1 0

/-- **A circuit of S MOD_6 and AND/OR gates (any depth, any fan-in) computing MOD_q (q = Q + 1, 6 ≢ 0 mod q) on
  n bits has n < 12 (2 S + 1) + Q + S.** -/
theorem ac_linQ (Q : Nat) (h6 : md (Q + 1) 6 ≠ 0) (n : Nat) (C : Nat → AG) (S o : Nat)
    (hc : ComputesACQ Q n C S o) : n < 12 * (2 * S + 1) + Q + S := by
  match Nat.lt_or_ge n (12 * (2 * S + 1) + Q + S) with
  | .inl h => exact h
  | .inr h =>
    exfalso
    have hle : (kl C S).length + S ≤ 2 * S := by
      rw [show 2 * S = S + S by lib_nat]; exact Nat.add_le_add_right (len_kl C S) S
    have hp : 6 ^ ((kl C S).length + S) ≤ 6 ^ (2 * S) := by
      match Nat.le.dest hle with
      | ⟨c, hc'⟩ => rw [← hc']; exact pw_le_exp _ c
    apply lin_fixQ Q h6 (kl C S) S (fun i => formG (C i)) (12 * (2 * S + 1)) n
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hp) (key12 (2 * S)))
      (Nat.le_trans (by rw [← Nat.add_assoc]; exact Nat.add_le_add_left (len_kl C S) _) h)
      (fun x => Nat.beq (vecA n x C S o) 1)
    · intro x
      show Nat.beq (vecA n x C S o) 1 = _
      rw [hc x]
      cases Nat.beq (md (Q + 1) (sw (fun _ => 1) x n)) 0 <;> rfl
    · intro x y hx hy hz
      show Nat.beq (vecA n x C S o) 1 = Nat.beq (vecA n y C S o) 1
      rw [vecA_eq n x y C S hx hy hz S (Nat.le_refl S) o]

end LibAccACLinQ

#print axioms LibAccACLinQ.nthB_ge
#print axioms LibAccACLinQ.sw_trunc
#print axioms LibAccACLinQ.E2_symm
#print axioms LibAccACLinQ.E2_hi
#print axioms LibAccACLinQ.pt_agr
#print axioms LibAccACLinQ.pt_form
#print axioms LibAccACLinQ.base_split
#print axioms LibAccACLinQ.cntF_mono
#print axioms LibAccACLinQ.lin_fixQ
#print axioms LibAccACLinQ.ac_linQ
