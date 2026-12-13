/-
  lib/TlatOldTr.lean — T46 shared library: the trace Tr from Gamma_0(N p) to Gamma_0(N) (lib/TlatTrace2) commutes
  with B_d for N = N' d: with c = N' (d u) (N' d u − p v = 1) the same representatives Rep_i(c) serve at level N and
  at level N', and Tr (B_d g) = B_d (Tr g) for Gamma_0(N' p)-invariant g. diag(d, 1) Rep_i = A_i diag(d, 1) with
  A_i ∈ Gamma_0(N') (lib/TlatBd.bd_move); A_i and Rep_k are matched by p | cross(bot A_i, bot Rep_k), which equals
  the TlatTrace2 relation for the row (d Rep_k.m10, Rep_k.m11) after multiplying by the unit d.
    count_gen       lib/TlatTrace2.count with a y − b x ≡ 1 mod p instead of = 1
    idvB_unit       d a' = 1 + p s ⇒ p | d e ↔ p | e
    rep_form, a_g0, cross_d   the matrices A_i and the cross-product identity
    tr_bd           Tr (B_d g) = B_d (Tr g)
    old_tr          OldBd (N' p) d f ⇒ OldBd N' d (Tr f)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatTrace2
import lib.TlatOldTn

namespace LibTlatOldTr
open DetChain LibRing LibHamSplit LibHamSL2 LibSL2Elem LibSL2Z LibSum LibSemi LibLegSum LibRelSum LibHeckeLattice
  LibGamma0 LibTlatTrace LibTlatTrace2 LibHeckeAct LibTlatBd LibTlatOldAL LibTlatOldTn

section
variable {V : Type} (K : CRing V)

theorem count_gen (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N u v : Int)
    (h1 : Z.add (Z.mul N u) (Z.neg (Z.mul ((q + 2 : Nat) : Int) v)) = Z.one)
    (x y a b e : Int) (hd : Z.add (Z.mul a y) (Z.neg (Z.mul b x)) = Z.add Z.one (Z.mul ((q + 2 : Nat) : Int) e)) :
    sum (toSemi K) (fun i => indK (toSemi K) (relv q (Z.mul N u) x y i)) (rng (q + 3)) = K.one := by
  have hp : 0 < q + 2 := Nat.zero_lt_succ _
  have hc : Z.mul N u = Z.add Z.one (Z.mul ((q + 2 : Nat) : Int) v) := by
    rw [show Z.mul N u = Z.add (Z.add (Z.mul N u) (Z.neg (Z.mul ((q + 2 : Nat) : Int) v))) (Z.mul ((q + 2 : Nat) : Int) v) by lib_ring, h1]
  -- the j-th non-identity entry: x (c j + 1) − y c = x (j + 1) − y + p v (x j − y)
  have ej : ∀ j : Nat, cross (x, y) (bot (Rep (Z.mul N u) (j + 1)))
      = Z.add (Z.add (Z.mul x (Z.add (j : Int) Z.one)) (Z.neg y))
          (Z.mul ((q + 2 : Nat) : Int) (Z.mul v (Z.add (Z.mul x (j : Int)) (Z.neg y)))) := fun j => by
    show Z.add (Z.mul x (Z.add (Z.mul (Z.mul N u) (j : Int)) Z.one)) (Z.neg (Z.mul y (Z.mul N u))) = _
    rw [hc]; lib_ring
  rw [sum_first K (fun i => indK (toSemi K) (relv q (Z.mul N u) x y i)) (q + 2)]
  have e0 : relv q (Z.mul N u) x y 0 = LibIntDvdB.idvB (q + 2) x := by
    unfold relv; exact congrArg (LibIntDvdB.idvB (q + 2)) (by show Z.add (Z.mul x Z.one) (Z.neg (Z.mul y Z.zero)) = x; lib_ring)
  rw [e0]
  cases hx : LibIntDvdB.idvB (q + 2) x with
  | true =>
    obtain ⟨s, hs⟩ := LibIntDvdB.idvB_sound _ _ hx
    -- p ∤ y, so no L_j matches
    have hz : ∀ j, j ∈ rng (q + 2) → indK (toSemi K) (relv q (Z.mul N u) x y (j + 1)) = K.zero := fun j _ => by
      cases hr : relv q (Z.mul N u) x y (j + 1) with
      | false => rfl
      | true =>
        exfalso
        have hr' := LibIntDvdB.idvB_sound _ _ hr
        unfold relv at hr'
        rw [ej] at hr'
        obtain ⟨t, ht⟩ := hr'
        generalize hm : (Z.mul v (Z.add (Z.mul x (j : Int)) (Z.neg y))) = m at ht
        have hy : y = Z.mul ((q + 2 : Nat) : Int) (Z.add (Z.add (Z.mul s (Z.add (j : Int) Z.one)) m) (Z.neg t)) := by
          calc y = Z.add (Z.add (Z.mul x (Z.add (j : Int) Z.one)) (Z.mul ((q + 2 : Nat) : Int) m))
                (Z.neg (Z.add (Z.add (Z.mul x (Z.add (j : Int) Z.one)) (Z.neg y)) (Z.mul ((q + 2 : Nat) : Int) m))) := by lib_ring
            _ = Z.add (Z.add (Z.mul x (Z.add (j : Int) Z.one)) (Z.mul ((q + 2 : Nat) : Int) m)) (Z.neg (Z.mul ((q + 2 : Nat) : Int) t)) := by rw [ht]
            _ = Z.add (Z.add (Z.mul (Z.mul ((q + 2 : Nat) : Int) s) (Z.add (j : Int) Z.one)) (Z.mul ((q + 2 : Nat) : Int) m)) (Z.neg (Z.mul ((q + 2 : Nat) : Int) t)) := by rw [hs]
            _ = _ := by lib_ring
        refine not_dvd_small q 1 (Nat.zero_lt_succ _) (Nat.succ_lt_succ (Nat.zero_lt_succ _))
          ⟨Z.add (Z.add (Z.mul a (Z.add (Z.add (Z.mul s (Z.add (j : Int) Z.one)) m) (Z.neg t))) (Z.neg (Z.mul b s))) (Z.neg e), ?_⟩
        show ((1 : Nat) : Int) = Z.mul ((q + 2 : Nat) : Int)
          (Z.add (Z.add (Z.mul a (Z.add (Z.add (Z.mul s (Z.add (j : Int) Z.one)) m) (Z.neg t))) (Z.neg (Z.mul b s))) (Z.neg e))
        calc ((1 : Nat) : Int) = Z.add (Z.add Z.one (Z.mul ((q + 2 : Nat) : Int) e)) (Z.neg (Z.mul ((q + 2 : Nat) : Int) e)) := by
              show Z.one = _; lib_ring
          _ = Z.add (Z.add (Z.mul a y) (Z.neg (Z.mul b x))) (Z.neg (Z.mul ((q + 2 : Nat) : Int) e)) := by rw [hd]
          _ = Z.add (Z.add (Z.mul a (Z.mul ((q + 2 : Nat) : Int) (Z.add (Z.add (Z.mul s (Z.add (j : Int) Z.one)) m) (Z.neg t))))
                (Z.neg (Z.mul b (Z.mul ((q + 2 : Nat) : Int) s)))) (Z.neg (Z.mul ((q + 2 : Nat) : Int) e)) := by rw [← hy, ← hs]
          _ = _ := by lib_ring
    rw [sum_ext_mem (toSemi K) _ (fun _ => (toSemi K).zero) (rng (q + 2)) hz, sum_zero (toSemi K)]
    show K.add K.one K.zero = K.one; lib_ring
  | false =>
    have hnx : ¬ LibGcd.IDv ((q + 2 : Nat) : Int) x := fun h => LibIntDvdB.idvB_false (q + 2) hp x hx h
    obtain ⟨w, s, hs⟩ := LibChi11.inv_mod (p := q + 2) hP hnx
    have hs' : Z.add (Z.mul w x) (Z.neg Z.one) = Z.mul ((q + 2 : Nat) : Int) s := hs
    obtain ⟨k, B, hB, hk⟩ := LibHeckeRep.red_b (Z.add (Z.mul w y) (Z.neg Z.one)) (q + 2) hp
    have pt : ∀ j, j ∈ rng (q + 2) → indK (toSemi K) (relv q (Z.mul N u) x y (j + 1))
        = indK (toSemi K) (decide (j = B)) := fun j hj => by
      have hj' := LibBinom.mem_rng hj
      cases hr : relv q (Z.mul N u) x y (j + 1) with
      | true =>
        have hr' := LibIntDvdB.idvB_sound _ _ hr
        unfold relv at hr; rw [ej] at hr'
        obtain ⟨r, hr2⟩ := hr'
        have e : j = B := LibGamma0Coset.diff_zero (q + 2) j B hj' hB
          ⟨Z.add (Z.add (Z.neg (Z.mul (Z.add (j : Int) Z.one) s)) (Z.mul w (Z.add r (Z.neg (Z.mul v (Z.add (Z.mul x (j : Int)) (Z.neg y))))))) (Z.neg k), by
            rw [← hk]
            calc Z.add (j : Int) (Z.neg (Z.add (Z.add (Z.mul w y) (Z.neg Z.one)) (Z.mul k ((q + 2 : Nat) : Int))))
                = Z.add (Z.add (Z.neg (Z.mul (Z.add (j : Int) Z.one) (Z.add (Z.mul w x) (Z.neg Z.one))))
                    (Z.mul w (Z.add (Z.add (Z.add (Z.mul x (Z.add (j : Int) Z.one)) (Z.neg y))
                      (Z.mul ((q + 2 : Nat) : Int) (Z.mul v (Z.add (Z.mul x (j : Int)) (Z.neg y)))))
                      (Z.neg (Z.mul ((q + 2 : Nat) : Int) (Z.mul v (Z.add (Z.mul x (j : Int)) (Z.neg y))))))))
                  (Z.neg (Z.mul k ((q + 2 : Nat) : Int))) := by lib_ring
              _ = _ := by rw [hs', hr2]; lib_ring⟩
        rw [e, decide_eq_true rfl]
      | false =>
        rw [decide_eq_false (fun e => ?_)]
        subst e
        unfold relv at hr
        refine absurd ?_ (LibIntDvdB.idvB_false (q + 2) hp _ hr)
        rw [ej]
        refine ⟨Z.add (Z.add (Z.mul s y) (Z.mul x k)) (Z.mul v (Z.add (Z.mul x (j : Int)) (Z.neg y))), ?_⟩
        have hj1 : Z.add (j : Int) Z.one = Z.add (Z.mul w y) (Z.mul k ((q + 2 : Nat) : Int)) := by
          rw [show Z.add (j : Int) Z.one = Z.add (Z.add (j : Int) Z.one) Z.zero by lib_ring, ← hk]; lib_ring
        rw [hj1]
        calc _ = Z.add (Z.add (Z.mul (Z.add (Z.mul w x) (Z.neg Z.one)) y) (Z.mul x (Z.mul k ((q + 2 : Nat) : Int))))
              (Z.mul ((q + 2 : Nat) : Int) (Z.mul v (Z.add (Z.mul x (j : Int)) (Z.neg y)))) := by lib_ring
          _ = _ := by rw [hs']; lib_ring
    rw [sum_ext_mem (toSemi K) _ _ (rng (q + 2)) pt, onehot_rng (toSemi K) B (q + 2) hB]
    show K.add K.zero K.one = K.one; lib_ring
end

theorem idvB_unit (q d : Nat) (a' s : Int)
    (h : Z.add (Z.mul (d : Int) a') (Z.neg (Z.mul ((q + 2 : Nat) : Int) s)) = Z.one) (e : Int) :
    LibIntDvdB.idvB (q + 2) (Z.mul (d : Int) e) = LibIntDvdB.idvB (q + 2) e := by
  have hp : 0 < q + 2 := Nat.zero_lt_succ _
  cases h1 : LibIntDvdB.idvB (q + 2) e with
  | true =>
    obtain ⟨k, hk⟩ := LibIntDvdB.idvB_sound _ _ h1
    exact LibIntDvdB.idvB_complete _ hp _ ⟨Z.mul (d : Int) k, by rw [hk]; lib_ring⟩
  | false =>
    cases h2 : LibIntDvdB.idvB (q + 2) (Z.mul (d : Int) e) with
    | false => rfl
    | true =>
      obtain ⟨k, hk⟩ := LibIntDvdB.idvB_sound _ _ h2
      have := LibIntDvdB.idvB_complete (q + 2) hp e ⟨Z.add (Z.mul a' k) (Z.neg (Z.mul s e)), by
        calc e = Z.mul (Z.add (Z.mul (d : Int) a') (Z.neg (Z.mul ((q + 2 : Nat) : Int) s))) e := by rw [h]; lib_ring
          _ = Z.add (Z.mul a' (Z.mul (d : Int) e)) (Z.neg (Z.mul (Z.mul ((q + 2 : Nat) : Int) s) e)) := by lib_ring
          _ = Z.add (Z.mul a' (Z.mul ((q + 2 : Nat) : Int) k)) (Z.neg (Z.mul (Z.mul ((q + 2 : Nat) : Int) s) e)) := by rw [hk]
          _ = _ := by lib_ring⟩
      rw [h1] at this; exact Bool.noConfusion this

section
variable (q : Nat) (N' : Int) (d : Nat) (u : Int)

/-- c = N' (d u). -/
def cc : Int := Z.mul N' (Z.mul (d : Int) u)

/-- Rep_i.m10 = d · cA i. -/
def cA : Nat → Int
  | 0 => Z.zero
  | _ + 1 => Z.mul N' u

theorem rep_form : ∀ i, Rep (cc N' d u) i
    = (⟨(Rep (cc N' d u) i).m00, (Rep (cc N' d u) i).m01, Z.mul (d : Int) (cA N' u i), (Rep (cc N' d u) i).m11⟩ : M2 Int)
  | 0 => by
    apply m2_ext
    · rfl
    · rfl
    · show Z.zero = Z.mul (d : Int) Z.zero; lib_ring
    · rfl
  | _ + 1 => by
    apply m2_ext
    · rfl
    · rfl
    · show Z.mul N' (Z.mul (d : Int) u) = Z.mul (d : Int) (Z.mul N' u); lib_ring
    · rfl

/-- A_i with diag(d, 1) Rep_i = A_i diag(d, 1). -/
def Ai (i : Nat) : M2 Int :=
  ⟨(Rep (cc N' d u) i).m00, Z.mul (d : Int) (Rep (cc N' d u) i).m01, cA N' u i, (Rep (cc N' d u) i).m11⟩

theorem diag_move (i : Nat) : mmul Z (U d 0 1) (Rep (cc N' d u) i) = mmul Z (Ai N' d u i) (U d 0 1) := by
  have e := bd_move d (Rep (cc N' d u) i).m00 (Rep (cc N' d u) i).m01 (cA N' u i) (Rep (cc N' d u) i).m11
  rw [← rep_form N' d u i] at e
  exact e

theorem m10_eq (i : Nat) : (Rep (cc N' d u) i).m10 = Z.mul (d : Int) (cA N' u i) :=
  congrArg M2.m10 (rep_form N' d u i)

theorem a_g0 (i : Nat) : G0 Z N' (Ai N' d u i) := by
  refine ⟨?_, ?_⟩
  · have hd : Z.add (Z.mul (Rep (cc N' d u) i).m00 (Rep (cc N' d u) i).m11)
        (Z.neg (Z.mul (Rep (cc N' d u) i).m01 (Rep (cc N' d u) i).m10)) = Z.one := det_rep _ i
    rw [m10_eq] at hd
    show Z.add (Z.mul (Rep (cc N' d u) i).m00 (Rep (cc N' d u) i).m11)
      (Z.neg (Z.mul (Z.mul (d : Int) (Rep (cc N' d u) i).m01) (cA N' u i))) = Z.one
    rw [← hd]; lib_ring
  · cases i with
    | zero => exact ⟨Z.zero, by show Z.zero = Z.mul N' Z.zero; lib_ring⟩
    | succ j => exact ⟨u, rfl⟩

theorem cross_d (i k : Nat) :
    Z.mul (d : Int) (cross (bot (Ai N' d u i)) (bot (Rep (cc N' d u) k)))
      = Z.neg (cross (Z.mul (d : Int) (Rep (cc N' d u) k).m10, (Rep (cc N' d u) k).m11) (bot (Rep (cc N' d u) i))) := by
  show Z.mul (d : Int) (Z.add (Z.mul (cA N' u i) (Rep (cc N' d u) k).m11) (Z.neg (Z.mul (Rep (cc N' d u) i).m11 (Rep (cc N' d u) k).m10)))
    = Z.neg (Z.add (Z.mul (Z.mul (d : Int) (Rep (cc N' d u) k).m10) (Rep (cc N' d u) i).m11)
      (Z.neg (Z.mul (Rep (cc N' d u) k).m11 (Rep (cc N' d u) i).m10)))
  rw [m10_eq N' d u i]; lib_ring

def rT (i k : Nat) : Bool := LibIntDvdB.idvB (q + 2) (cross (bot (Ai N' d u i)) (bot (Rep (cc N' d u) k)))

theorem rT_eq (v : Int) (h1 : Z.add (Z.mul N' (Z.mul (d : Int) u)) (Z.neg (Z.mul ((q + 2 : Nat) : Int) v)) = Z.one)
    (i k : Nat) : rT q N' d u i k = relv q (cc N' d u) (Z.mul (d : Int) (Rep (cc N' d u) k).m10) (Rep (cc N' d u) k).m11 i := by
  have hu : Z.add (Z.mul (d : Int) (Z.mul N' u)) (Z.neg (Z.mul ((q + 2 : Nat) : Int) v)) = Z.one := by rw [← h1]; lib_ring
  show LibIntDvdB.idvB (q + 2) _ = LibIntDvdB.idvB (q + 2) _
  rw [← idvB_unit q d (Z.mul N' u) v hu, cross_d, idvB_neg (q + 2) (Nat.zero_lt_succ _)]
end

section
variable {V : Type} (K : CRing V)

theorem cnt_i (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N' : Int) (d : Nat) (u v : Int)
    (h1 : Z.add (Z.mul N' (Z.mul (d : Int) u)) (Z.neg (Z.mul ((q + 2 : Nat) : Int) v)) = Z.one) (k : Nat) :
    sum (toSemi K) (fun i => indK (toSemi K) (rT q N' d u i k)) (rng (q + 3)) = K.one := by
  rw [sum_ext (toSemi K) _ _ (fun i => by rw [rT_eq q N' d u v h1 i k])]
  cases k with
  | zero =>
    exact count_gen K q hP N' (Z.mul (d : Int) u) v h1 _ _ Z.one Z.zero Z.zero
      (by show Z.add (Z.mul Z.one Z.one) (Z.neg (Z.mul Z.zero (Z.mul (d : Int) Z.zero))) = _; lib_ring)
  | succ l =>
    have hc : cc N' d u = Z.add Z.one (Z.mul ((q + 2 : Nat) : Int) v) := by
      show Z.mul N' (Z.mul (d : Int) u) = _
      rw [show Z.mul N' (Z.mul (d : Int) u) = Z.add (Z.add (Z.mul N' (Z.mul (d : Int) u)) (Z.neg (Z.mul ((q + 2 : Nat) : Int) v)))
        (Z.mul ((q + 2 : Nat) : Int) v) by lib_ring, h1]
    exact count_gen K q hP N' (Z.mul (d : Int) u) v h1 _ _ Z.zero (Z.neg (Z.mul N' u)) (Z.add v (Z.mul v (cc N' d u)))
      (by
        show Z.add (Z.mul Z.zero _) (Z.neg (Z.mul (Z.neg (Z.mul N' u)) (Z.mul (d : Int) (cc N' d u)))) = _
        calc _ = Z.mul (cc N' d u) (cc N' d u) := by simp only [cc]; lib_ring
          _ = _ := by rw [hc]; lib_ring)

/-- **The trace commutes with B_d.** -/
theorem tr_bd (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N' : Int) (d : Nat) (u v : Int)
    (h1 : Z.add (Z.mul N' (Z.mul (d : Int) u)) (Z.neg (Z.mul ((q + 2 : Nat) : Int) v)) = Z.one)
    (g : V × V → V) (hg : ∀ γ, G0 Z (Z.mul N' ((q + 2 : Nat) : Int)) γ → ∀ ω, g (actC K γ ω) = g ω) (ω : V × V) :
    Tr2 K q (cc N' d u) (Bd K d g) ω = Bd K d (Tr2 K q (cc N' d u) g) ω := by
  show sum (toSemi K) (fun i => g (actC K (U d 0 1) (actC K (Rep (cc N' d u) i) ω))) (rng (q + 3))
    = sum (toSemi K) (fun k => g (actC K (Rep (cc N' d u) k) (actC K (U d 0 1) ω))) (rng (q + 3))
  rw [sum_ext (toSemi K) _ (fun i => g (actC K (Ai N' d u i) (actC K (U d 0 1) ω))) (fun i => by
    rw [← actC_mul, diag_move, actC_mul])]
  refine rel_sum (toSemi K) (rT q N' d u) (rng (q + 3)) (rng (q + 3)) _ _ (fun i _ => ?_)
    (fun k _ => cnt_i K q hP N' d u v h1 k) (fun i k hr => ?_)
  · have hA := (a_g0 N' d u i).1
    exact count K q hP N' (Z.mul (d : Int) u) v h1 _ _ (Ai N' d u i).m00 (Ai N' d u i).m01
      (by have hd' : Z.add (Z.mul (Ai N' d u i).m00 (Ai N' d u i).m11) (Z.neg (Z.mul (Ai N' d u i).m01 (Ai N' d u i).m10)) = Z.one := hA
          exact hd')
  · have hM := rel_g0 N' ((q + 2 : Nat) : Int) (Z.mul (d : Int) u) v h1 (a_g0 N' d u i) (rep_g0 N' (Z.mul (d : Int) u) k)
      (LibIntDvdB.idvB_sound _ _ hr)
    show g (actC K (Ai N' d u i) (actC K (U d 0 1) ω)) = g (actC K (Rep (cc N' d u) k) (actC K (U d 0 1) ω))
    rw [← adj_cancel (Ai N' d u i) (Rep (cc N' d u) k) (det_rep _ k), actC_mul]
    exact hg _ hM _

/-- **Oldforms are closed under the trace.** -/
theorem old_tr (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N' : Int) (d : Nat) (u v : Int)
    (h1 : Z.add (Z.mul N' (Z.mul (d : Int) u)) (Z.neg (Z.mul ((q + 2 : Nat) : Int) v)) = Z.one)
    (f : V × V → V) (hf : OldBd K (Z.mul N' ((q + 2 : Nat) : Int)) d f) :
    OldBd K N' d (Tr2 K q (cc N' d u) f) := by
  obtain ⟨g, hg, e⟩ := hf
  refine ⟨Tr2 K q (cc N' d u) g, fun γ hγ ω => tr2_inv K q hP N' (Z.mul (d : Int) u) v h1 g hg γ hγ ω, fun ω => ?_⟩
  have e' : Tr2 K q (cc N' d u) f ω = Tr2 K q (cc N' d u) (Bd K d g) ω :=
    sum_ext (toSemi K) _ _ (fun i => by
      show f (actC K (Rep (cc N' d u) i) ω) = Bd K d g (actC K (Rep (cc N' d u) i) ω)
      exact e _) _
  rw [e']
  exact tr_bd K q hP N' d u v h1 g hg ω
end

end LibTlatOldTr

#print axioms LibTlatOldTr.count_gen
#print axioms LibTlatOldTr.idvB_unit
#print axioms LibTlatOldTr.rep_form
#print axioms LibTlatOldTr.diag_move
#print axioms LibTlatOldTr.m10_eq
#print axioms LibTlatOldTr.a_g0
#print axioms LibTlatOldTr.cross_d
#print axioms LibTlatOldTr.rT_eq
#print axioms LibTlatOldTr.cnt_i
#print axioms LibTlatOldTr.tr_bd
#print axioms LibTlatOldTr.old_tr
