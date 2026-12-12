/-
  lib/TlatTnComm.lean — T46 shared library: the Hecke operator T_n commutes with B_d on translation-invariant lattice
  functions when (d, n) = 1. Writing the representatives as [[A, B], [0, D]] (A D = n, 0 ≤ B < D),
    T_n (B_d f) picks f([[d A, d B], [0, D]] ω),   B_d (T_n f) picks f([[d A, B], [0, D]] ω),
  and B ↦ d B is a permutation of the residues mod D because d is a unit mod D; translation invariance of f makes the
  summand depend on B mod D only.
    perm_res        φ(B + k D) = φ(B), d e ≡ 1 mod D ⇒ Σ_{b<D} φ(d b) = Σ_{b<D} φ(b)
    trunc_blt       Σ_{b<M} [b < c] F(b) = Σ_{b<c} F(b) for c ≤ M
    tn_bd           f(T_b ω) = f(ω), (d, n + 1) = 1 ⇒ T_{n+1} (B_d f) = B_d (T_{n+1} f)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatNebDec
import lib.TlatLin

namespace LibTlatTnComm
open DetChain LibRing LibHamSplit LibHamSL2 LibSL2Elem LibSL2Z LibSum LibSemi LibLegSum LibRelSum LibHeckeLattice
  LibGamma0 LibHeckeAct LibHeckeSum LibHeckeBox LibTlatBd LibHeckeRep

section
variable {V : Type} (K : CRing V)

theorem ind_and (b c : Bool) : indK (toSemi K) (b && c) = K.mul (indK (toSemi K) b) (indK (toSemi K) c) := by
  cases b <;> cases c
  · show K.zero = K.mul K.zero K.zero; lib_ring
  · show K.zero = K.mul K.zero K.one; lib_ring
  · show K.zero = K.mul K.one K.zero; lib_ring
  · show K.one = K.mul K.one K.one; lib_ring

/-- A residue class mod D has exactly one representative below D. -/
theorem count_res (D : Nat) (hD : 0 < D) (X : Int) (P : Nat → Bool)
    (hP : ∀ c, P c = LibIntDvdB.idvB D (Z.add X (Z.neg (c : Int)))) :
    sum (toSemi K) (fun c => indK (toSemi K) (P c)) (rng D) = K.one := by
  obtain ⟨k, B0, hB0, hk⟩ := red_b X D hD
  have pt : ∀ c, c ∈ rng D → indK (toSemi K) (P c) = indK (toSemi K) (decide (c = B0)) := fun c hc => by
    have hcD := LibBinom.mem_rng hc
    rw [hP]
    cases h : LibIntDvdB.idvB D (Z.add X (Z.neg (c : Int))) with
    | true =>
      obtain ⟨t, ht⟩ := LibIntDvdB.idvB_sound _ _ h
      replace ht : Z.add X (Z.neg (c : Int)) = Z.mul (D : Int) t := ht
      have e : B0 = c := LibGamma0Coset.diff_zero D B0 c hB0 hcD ⟨Z.add k t, by
        rw [← hk]
        calc Z.add (Z.add X (Z.mul k (D : Int))) (Z.neg (c : Int))
            = Z.add (Z.add X (Z.neg (c : Int))) (Z.mul k (D : Int)) := by lib_ring
          _ = Z.add (Z.mul (D : Int) t) (Z.mul k (D : Int)) := by rw [ht]
          _ = _ := by lib_ring⟩
      rw [decide_eq_true e.symm]
    | false =>
      cases hd : decide (c = B0) with
      | false => rfl
      | true =>
        have e : c = B0 := of_decide_eq_true hd
        subst e
        have := LibIntDvdB.idvB_complete D hD (Z.add X (Z.neg (c : Int))) ⟨Z.neg k, by
          rw [← hk]; lib_ring⟩
        rw [h] at this
        exact Bool.noConfusion this
  rw [sum_ext_mem (toSemi K) _ _ (rng D) pt]
  exact onehot_rng (toSemi K) B0 D hB0

/-- **A unit permutes the residues**: if φ has period D and d e ≡ 1 mod D, Σ_{b<D} φ(d b) = Σ_{b<D} φ(b). -/
theorem perm_res (D : Nat) (hD : 0 < D) (d e : Int) (hde : dv Z (D : Int) (Z.add (Z.mul d e) (Z.neg Z.one)))
    (φ : Int → V) (hper : ∀ B k, φ (Z.add B (Z.mul k (D : Int))) = φ B) :
    sum (toSemi K) (fun (b : Nat) => φ (Z.mul d (b : Int))) (rng D) = sum (toSemi K) (fun (b : Nat) => φ (b : Int)) (rng D) := by
  obtain ⟨s, hs⟩ := hde
  refine rel_sum (toSemi K) (fun (b c : Nat) => LibIntDvdB.idvB D (Z.add (Z.mul d (b : Int)) (Z.neg (c : Int)))) (rng D) (rng D) _ _
    (fun b _ => count_res K D hD _ _ (fun c => rfl)) (fun c _ => ?_) (fun b c h => ?_)
  · -- the partner of c is the residue of e c
    obtain ⟨k, B1, hB1, hk⟩ := red_b (Z.mul e (c : Int)) D hD
    have pt : ∀ b : Nat, LibIntDvdB.idvB D (Z.add (Z.mul d (b : Int)) (Z.neg (c : Int))) = LibIntDvdB.idvB D (Z.add (B1 : Int) (Z.neg (b : Int))) :=
      fun b => by
        cases h1 : LibIntDvdB.idvB D (Z.add (Z.mul d (b : Int)) (Z.neg (c : Int))) with
        | true =>
          obtain ⟨t, ht⟩ := LibIntDvdB.idvB_sound _ _ h1
          replace ht : Z.add (Z.mul d (b : Int)) (Z.neg (c : Int)) = Z.mul (D : Int) t := ht
          refine (LibIntDvdB.idvB_complete D hD _ ⟨Z.add (Z.add k (Z.neg (Z.mul e t))) (Z.mul s (b : Int)), ?_⟩).symm
          rw [← hk]
          calc Z.add (Z.add (Z.mul e (c : Int)) (Z.mul k (D : Int))) (Z.neg (b : Int))
              = Z.add (Z.add (Z.mul k (D : Int)) (Z.neg (Z.mul e (Z.add (Z.mul d (b : Int)) (Z.neg (c : Int))))))
                  (Z.mul (Z.add (Z.mul d e) (Z.neg Z.one)) (b : Int)) := by lib_ring
            _ = Z.add (Z.add (Z.mul k (D : Int)) (Z.neg (Z.mul e (Z.mul (D : Int) t)))) (Z.mul (Z.mul (D : Int) s) (b : Int)) := by
                rw [ht, hs]
            _ = _ := by lib_ring
        | false =>
          cases h2 : LibIntDvdB.idvB D (Z.add (B1 : Int) (Z.neg (b : Int))) with
          | false => rfl
          | true =>
            obtain ⟨t, ht⟩ := LibIntDvdB.idvB_sound _ _ h2
            replace ht : Z.add (B1 : Int) (Z.neg (b : Int)) = Z.mul (D : Int) t := ht
            have := LibIntDvdB.idvB_complete D hD (Z.add (Z.mul d (b : Int)) (Z.neg (c : Int)))
              ⟨Z.add (Z.add (Z.mul d k) (Z.neg (Z.mul d t))) (Z.mul s (c : Int)), by
                have hb : (b : Int) = Z.add (B1 : Int) (Z.neg (Z.mul (D : Int) t)) := by
                  rw [← ht]; lib_ring
                rw [hb, ← hk]
                calc Z.add (Z.mul d (Z.add (Z.add (Z.mul e (c : Int)) (Z.mul k (D : Int))) (Z.neg (Z.mul (D : Int) t)))) (Z.neg (c : Int))
                    = Z.add (Z.add (Z.mul (Z.mul d k) (D : Int)) (Z.neg (Z.mul (Z.mul d t) (D : Int))))
                        (Z.mul (Z.add (Z.mul d e) (Z.neg Z.one)) (c : Int)) := by lib_ring
                  _ = Z.add (Z.add (Z.mul (Z.mul d k) (D : Int)) (Z.neg (Z.mul (Z.mul d t) (D : Int))))
                        (Z.mul (Z.mul (D : Int) s) (c : Int)) := by rw [hs]
                  _ = _ := by lib_ring⟩
            rw [h1] at this
            exact Bool.noConfusion this
    exact count_res K D hD (B1 : Int) _ pt
  · obtain ⟨t, ht⟩ := LibIntDvdB.idvB_sound _ _ h
    show φ (Z.mul d (b : Int)) = φ (c : Int)
    have ht' : Z.add (Z.mul d (b : Int)) (Z.neg (c : Int)) = Z.mul (D : Int) t := ht
    rw [show Z.mul d (b : Int) = Z.add (c : Int) (Z.mul t (D : Int)) by
      rw [show Z.mul d (b : Int) = Z.add (Z.add (Z.mul d (b : Int)) (Z.neg (c : Int))) (c : Int) by lib_ring, ht']; lib_ring]
    exact hper _ _

theorem blt_false (c : Nat) : ∀ i, Nat.blt (c + i) c = false := fun i => by
  cases h : Nat.blt (c + i) c with
  | false => rfl
  | true =>
    exact absurd (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_right c i)) (Nat.le_of_ble_eq_true h))
      (Nat.not_succ_le_self c)

/-- Σ_{b<M} [b < c] F(b) = Σ_{b<c} F(b) for c ≤ M. -/
theorem trunc_blt (c M : Nat) (hc : c ≤ M) (F : Nat → V) :
    sum (toSemi K) (fun b => K.mul (indK (toSemi K) (Nat.blt b c)) (F b)) (rng M) = sum (toSemi K) F (rng c) := by
  obtain ⟨k, hk⟩ := Nat.le.dest hc
  subst hk
  rw [rng_add, sum_append, sum_map]
  have h1 : ∀ b, b ∈ rng c → K.mul (indK (toSemi K) (Nat.blt b c)) (F b) = F b := fun b hb => by
    have e : Nat.blt b c = true := Nat.ble_eq_true_of_le (LibBinom.mem_rng hb)
    rw [e]
    show K.mul K.one (F b) = F b; lib_ring
  have h2 : ∀ i, i ∈ rng k → K.mul (indK (toSemi K) (Nat.blt (c + i) c)) (F (c + i)) = (toSemi K).zero := fun i _ => by
    rw [blt_false]
    show K.mul K.zero (F (c + i)) = K.zero; lib_ring
  rw [sum_ext_mem (toSemi K) _ _ (rng c) h1, sum_ext_mem (toSemi K) _ _ (rng k) h2, sum_zero (toSemi K)]
  show K.add _ K.zero = _; lib_ring

/-- The upper triangular matrix [[a, B], [0, D]] with an integer B. -/
def Mx (a : Int) (B : Int) (D : Nat) : M2 Int := ⟨a, B, Z.zero, (D : Int)⟩

theorem left_mx (d A B D : Nat) : mmul Z (U d 0 1) (U A B D) = Mx (Z.mul (d : Int) (A : Int)) (Z.mul (d : Int) (B : Int)) D := by
  apply m2_ext
  · show Z.add (Z.mul (d : Int) (A : Int)) (Z.mul ((0 : Nat) : Int) Z.zero) = Z.mul (d : Int) (A : Int)
    rw [show ((0 : Nat) : Int) = Z.zero from rfl]; lib_ring
  · show Z.add (Z.mul (d : Int) (B : Int)) (Z.mul ((0 : Nat) : Int) (D : Int)) = Z.mul (d : Int) (B : Int)
    rw [show ((0 : Nat) : Int) = Z.zero from rfl]; lib_ring
  · show Z.add (Z.mul Z.zero (A : Int)) (Z.mul ((1 : Nat) : Int) Z.zero) = Z.zero; lib_ring
  · show Z.add (Z.mul Z.zero (B : Int)) (Z.mul ((1 : Nat) : Int) (D : Int)) = (D : Int)
    rw [show ((1 : Nat) : Int) = Z.one from rfl]; lib_ring

theorem right_mx (d A B D : Nat) : mmul Z (U A B D) (U d 0 1) = Mx (Z.mul (d : Int) (A : Int)) (B : Int) D := by
  apply m2_ext
  · show Z.add (Z.mul (A : Int) (d : Int)) (Z.mul (B : Int) Z.zero) = Z.mul (d : Int) (A : Int); lib_ring
  · show Z.add (Z.mul (A : Int) ((0 : Nat) : Int)) (Z.mul (B : Int) ((1 : Nat) : Int)) = (B : Int)
    rw [show ((1 : Nat) : Int) = Z.one from rfl, show ((0 : Nat) : Int) = Z.zero from rfl]; lib_ring
  · show Z.add (Z.mul Z.zero (d : Int)) (Z.mul (D : Int) Z.zero) = Z.zero; lib_ring
  · show Z.add (Z.mul Z.zero ((0 : Nat) : Int)) (Z.mul (D : Int) ((1 : Nat) : Int)) = (D : Int)
    rw [show ((1 : Nat) : Int) = Z.one from rfl, show ((0 : Nat) : Int) = Z.zero from rfl]; lib_ring

theorem mx_period (f : V × V → V) (hfT : ∀ b ω, f (actC K (e12 Z b) ω) = f ω) (a : Int) (D : Nat) (ω : V × V)
    (B k : Int) : f (actC K (Mx a (Z.add B (Z.mul k (D : Int))) D) ω) = f (actC K (Mx a B D) ω) := by
  have e : Mx a (Z.add B (Z.mul k (D : Int))) D = mmul Z (e12 Z k) (Mx a B D) := by
    apply m2_ext
    · show a = Z.add (Z.mul Z.one a) (Z.mul k Z.zero); lib_ring
    · show Z.add B (Z.mul k (D : Int)) = Z.add (Z.mul Z.one B) (Z.mul k (D : Int)); lib_ring
    · show Z.zero = Z.add (Z.mul Z.zero a) (Z.mul Z.one Z.zero); lib_ring
    · show (D : Int) = Z.add (Z.mul Z.zero B) (Z.mul Z.one (D : Int)); lib_ring
  rw [e, actC_mul, hfT]

/-- **T_n commutes with B_d** for (d, n + 1) = 1, on translation-invariant f. -/
theorem tn_bd (n d : Nat) (hc : LibCRTList.cop d (n + 1)) (f : V × V → V)
    (hfT : ∀ b ω, f (actC K (e12 Z b) ω) = f ω) (ω : V × V) :
    Tlat K n (Bd K d f) ω = Bd K d (Tlat K n f) ω := by
  show sum (toSemi K) (fun x => K.mul (indK (toSemi K) (validB n x)) (f (actC K (U d 0 1) (actC K (Ut x) ω)))) (box (n + 2))
    = sum (toSemi K) (fun x => K.mul (indK (toSemi K) (validB n x)) (f (actC K (Ut x) (actC K (U d 0 1) ω)))) (box (n + 2))
  rw [sum_box, sum_box]
  refine sum_ext (toSemi K) _ _ (fun a => ?_) _
  refine Eq.trans (sum_swap (toSemi K) (fun b D => K.mul (indK (toSemi K) (validB n (a, b, D)))
      (f (actC K (U d 0 1) (actC K (Ut (a, b, D)) ω)))) (rng (n + 2)) (rng (n + 2)))
    (Eq.trans ?_ (sum_swap (toSemi K) (fun b D => K.mul (indK (toSemi K) (validB n (a, b, D)))
      (f (actC K (Ut (a, b, D)) (actC K (U d 0 1) ω)))) (rng (n + 2)) (rng (n + 2))).symm)
  refine sum_ext_mem (toSemi K) _ _ _ (fun D hD => ?_)
  have hDn := LibBinom.mem_rng hD
  -- split the indicator
  have sp : ∀ F : Nat → V, sum (toSemi K) (fun b => K.mul (indK (toSemi K) (validB n (a, b, D))) (F b)) (rng (n + 2))
      = K.mul (indK (toSemi K) (Nat.beq (a * D) (n + 1)))
          (sum (toSemi K) (fun b => K.mul (indK (toSemi K) (Nat.blt b D)) (F b)) (rng (n + 2))) := fun F => by
    refine Eq.trans (sum_ext (toSemi K) _ _ (fun b => ?_) _) (mul_sum (toSemi K) _ _ _).symm
    show K.mul (indK (toSemi K) (Nat.beq (a * D) (n + 1) && Nat.blt b D)) (F b)
      = K.mul (indK (toSemi K) (Nat.beq (a * D) (n + 1))) (K.mul (indK (toSemi K) (Nat.blt b D)) (F b))
    rw [ind_and]; lib_ring
  rw [sp (fun b => f (actC K (U d 0 1) (actC K (Ut (a, b, D)) ω))), sp (fun b => f (actC K (Ut (a, b, D)) (actC K (U d 0 1) ω)))]
  cases hb : Nat.beq (a * D) (n + 1) with
  | false => show K.mul K.zero _ = K.mul K.zero _; lib_ring
  | true =>
    refine congrArg (K.mul (indK (toSemi K) true)) ?_
    have hAD : a * D = n + 1 := Nat.eq_of_beq_eq_true hb
    have hD0 : 0 < D := pos_r hAD
    rw [trunc_blt K D (n + 2) (Nat.le_of_lt hDn), trunc_blt K D (n + 2) (Nat.le_of_lt hDn)]
    -- d is a unit mod D
    have hcop : ∀ g, g ∣ d → g ∣ D → g = 1 := fun g h1 h2 =>
      hc g h1 (LibCRTList.dvd_trans' h2 ⟨a, by rw [← hAD]; exact Nat.mul_comm a D⟩)
    obtain ⟨u, v, huv⟩ := LibGcd.coprime_bezout hcop
    have hde : dv Z (D : Int) (Z.add (Z.mul (d : Int) u) (Z.neg Z.one)) := ⟨Z.neg v, by
      have h' : Z.add (Z.mul u (d : Int)) (Z.mul v (D : Int)) = Z.one := huv
      rw [← h']; lib_ring⟩
    refine Eq.trans (sum_ext (toSemi K) _ (fun (b : Nat) => f (actC K (Mx (Z.mul (d : Int) (a : Int)) (Z.mul (d : Int) (b : Int)) D) ω))
      (fun b => by show f (actC K (U d 0 1) (actC K (U a b D) ω)) = _; rw [← actC_mul, left_mx]) _) ?_
    refine Eq.trans ?_ (sum_ext (toSemi K) (fun (b : Nat) => f (actC K (Mx (Z.mul (d : Int) (a : Int)) (b : Int) D) ω)) _
      (fun b => by show _ = f (actC K (U a b D) (actC K (U d 0 1) ω)); rw [← actC_mul, right_mx]) _)
    exact perm_res K D hD0 (d : Int) u hde (fun B => f (actC K (Mx (Z.mul (d : Int) (a : Int)) B D) ω))
      (fun B k => mx_period K f hfT _ D ω B k)
end

end LibTlatTnComm

#print axioms LibTlatTnComm.ind_and
#print axioms LibTlatTnComm.count_res
#print axioms LibTlatTnComm.perm_res
#print axioms LibTlatTnComm.blt_false
#print axioms LibTlatTnComm.trunc_blt
#print axioms LibTlatTnComm.left_mx
#print axioms LibTlatTnComm.right_mx
#print axioms LibTlatTnComm.mx_period
#print axioms LibTlatTnComm.tn_bd
