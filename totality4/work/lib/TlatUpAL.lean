/-
  lib/TlatUpAL.lean — T46 shared library: the operator U_p (lib/TlatUp) commutes with an Atkin–Lehner matrix
  W_Q = WQ Q M x y z w (lib/TlatAL) on Gamma_0(QM)-invariant lattice functions when p | M, M = p m.
  W_Q U_b = G_b W_Q with G_b = lib/TlatAL.gq for γ = U_b = [[1, b], [0, p]]; G_b = γ_b U_{b'} with γ_b ∈ Gamma_0(N)
  exactly when p | e0 + b Q x² − b' (e0 = (p − 1) x y). Since (Q x²)(Q w²) = (Q x w)² ≡ 1 mod p this pairs
  b ↔ b' one to one.
    idvB_neg, count_aff      n | −e ↔ n | e; for a a' ≡ 1 mod n, v ↦ [n | u − a v] has exactly one zero v < n
    gmB, gmB_mul, gmB_G0     γ_b with G_b = γ_b U_{b'} and γ_b ∈ Gamma_0(QM)
    up_al                    U_p (f ∘ W_Q) = (U_p f) ∘ W_Q
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatUp
import lib.TlatAL

namespace LibTlatUpAL
open DetChain LibRing LibHamSplit LibSL2Elem LibSL2Z LibSum LibSemi LibLegSum LibRelSum LibHeckeSum LibHeckeLattice
  LibGamma0 LibHeckeAct LibTlatAL LibTlatUp

theorem idvB_neg (n : Nat) (hn : 0 < n) (e : Int) : LibIntDvdB.idvB n (Z.neg e) = LibIntDvdB.idvB n e := by
  cases h1 : LibIntDvdB.idvB n e with
  | true =>
    obtain ⟨k, hk⟩ := LibIntDvdB.idvB_sound _ _ h1
    exact LibIntDvdB.idvB_complete _ hn _ ⟨Z.neg k, by rw [hk]; lib_ring⟩
  | false =>
    cases h2 : LibIntDvdB.idvB n (Z.neg e) with
    | false => rfl
    | true =>
      obtain ⟨k, hk⟩ := LibIntDvdB.idvB_sound _ _ h2
      have := LibIntDvdB.idvB_complete n hn e ⟨Z.neg k, by
        calc e = Z.neg (Z.neg e) := by lib_ring
          _ = Z.neg (Z.mul (n : Int) k) := by rw [hk]
          _ = _ := by lib_ring⟩
      rw [h1] at this; exact Bool.noConfusion this

section
variable {R : Type} (K : CSemi R)

/-- **Affine counting**: for a a' = 1 + n s, exactly one v < n has n | u − a v. -/
theorem count_aff (q : Nat) (u a a' s : Int)
    (h : Z.add (Z.mul a a') (Z.neg (Z.mul ((q + 2 : Nat) : Int) s)) = Z.one) :
    sum K (fun (v : Nat) => indK K (LibIntDvdB.idvB (q + 2) (Z.add u (Z.neg (Z.mul a (v : Int)))))) (rng (q + 2)) = K.one := by
  obtain ⟨k, B, hB, hk⟩ := LibHeckeRep.red_b (Z.mul a' u) (q + 2) (hp0 q)
  have pt : ∀ v, v ∈ rng (q + 2) → indK K (LibIntDvdB.idvB (q + 2) (Z.add u (Z.neg (Z.mul a (v : Int)))))
      = indK K (decide (v = B)) := fun v hv => by
    have hv' := LibBinom.mem_rng hv
    cases hr : LibIntDvdB.idvB (q + 2) (Z.add u (Z.neg (Z.mul a (v : Int)))) with
    | true =>
      obtain ⟨t, ht⟩ := LibIntDvdB.idvB_sound _ _ hr
      have e : v = B := LibGamma0Coset.diff_zero (q + 2) v B hv' hB
        ⟨Z.add (Z.add (Z.neg (Z.mul a' t)) (Z.neg (Z.mul s (v : Int)))) (Z.neg k), by
          rw [← hk]
          have h1 : Z.add (v : Int) (Z.neg (Z.add (Z.mul a' u) (Z.mul k ((q + 2 : Nat) : Int))))
              = Z.add (Z.add (Z.neg (Z.mul a' (Z.add u (Z.neg (Z.mul a (v : Int))))))
                  (Z.mul ((q + 2 : Nat) : Int) (Z.add (Z.neg (Z.mul s (v : Int))) (Z.neg k))))
                (Z.mul (v : Int) (Z.add Z.one (Z.neg (Z.add (Z.mul a a') (Z.neg (Z.mul ((q + 2 : Nat) : Int) s)))))) := by
            lib_ring
          exact h1.trans (by rw [ht, h]; lib_ring)⟩
      rw [e, decide_eq_true rfl]
    | false =>
      rw [decide_eq_false (fun e => ?_)]
      subst e
      refine absurd ?_ (LibIntDvdB.idvB_false (q + 2) (hp0 q) _ hr)
      refine ⟨Z.add (Z.neg (Z.mul u s)) (Z.neg (Z.mul a k)), ?_⟩
      rw [← hk]
      have h1 : Z.add u (Z.neg (Z.mul a (Z.add (Z.mul a' u) (Z.mul k ((q + 2 : Nat) : Int)))))
          = Z.add (Z.mul ((q + 2 : Nat) : Int) (Z.add (Z.neg (Z.mul u s)) (Z.neg (Z.mul a k))))
            (Z.mul u (Z.add Z.one (Z.neg (Z.add (Z.mul a a') (Z.neg (Z.mul ((q + 2 : Nat) : Int) s)))))) := by
        lib_ring
      exact h1.trans (by rw [h]; lib_ring)
  rw [sum_ext_mem K _ _ (rng (q + 2)) pt]
  exact onehot_rng K B (q + 2) hB
end

section
variable (q : Nat) (Q m x y z w : Int)

/-- P = p as an integer. -/
def Pz : Int := ((q + 2 : Nat) : Int)
/-- e0 = (p − 1) x y. -/
def e0 : Int := Z.add (Z.mul (Pz q) (Z.mul x y)) (Z.neg (Z.mul x y))
/-- The relation b ~ b': p | e0 + b Q x² − b'. -/
def rA (b b' : Nat) : Bool :=
  LibIntDvdB.idvB (q + 2) (Z.add (Z.add (e0 q x y) (Z.mul (b : Int) (Z.mul Q (Z.mul x x)))) (Z.neg (Z.mul Z.one (b' : Int))))

/-- G_b = W_Q U_b adj(W_Q) / Q. -/
def Gb (b : Nat) : M2 Int := gq Q (Z.mul (Pz q) m) x y z w Z.one (b : Int) Z.zero (Pz q)

/-- γ_b for a witness T of p | e0 + b Q x² − b'. -/
def gmB (b b' : Nat) (T : Int) : M2 Int :=
  ⟨(Gb q Q m x y z w b).m00,
   Z.add T (Z.neg (Z.mul (Z.mul m (Z.add (Z.add (Z.mul y z) (Z.neg (Z.mul (Z.mul (Z.mul Q x) (b : Int)) z)))
     (Z.neg (Z.mul (Z.mul (Pz q) y) z)))) (b' : Int))),
   (Gb q Q m x y z w b).m10,
   Z.add (Z.add (Z.add (Z.mul (Z.mul (Z.mul (Z.mul Q m) z) (b : Int)) x) (Z.mul (Z.mul Q w) x)) (Z.neg (Z.mul (Z.mul m z) y)))
     (Z.neg (Z.mul (Z.mul (Z.mul Q m) (sub Z (sub Z (Z.mul z w) (Z.mul (Z.mul (Z.mul z z) (b : Int)) (Z.mul (Pz q) m)))
       (Z.mul (Z.mul w (Pz q)) z))) (b' : Int)))⟩

theorem w_move (h : sub Z (Z.mul (Z.mul Q x) w) (Z.mul (Z.mul y (Z.mul (Pz q) m)) z) = Z.one) (b : Nat) :
    mmul Z (WQ Q (Z.mul (Pz q) m) x y z w) (U 1 b (q + 2)) = mmul Z (Gb q Q m x y z w b) (WQ Q (Z.mul (Pz q) m) x y z w) := by
  have e : U 1 b (q + 2) = (⟨Z.one, (b : Int), Z.mul (Z.mul Q (Z.mul (Pz q) m)) Z.zero, Pz q⟩ : M2 Int) := by
    apply m2_ext
    · rfl
    · rfl
    · show Z.zero = Z.mul (Z.mul Q (Z.mul (Pz q) m)) Z.zero; lib_ring
    · rfl
  rw [e]; exact al_move Q (Z.mul (Pz q) m) x y z w _ _ _ _ h

theorem gmB_mul (h : sub Z (Z.mul (Z.mul Q x) w) (Z.mul (Z.mul y (Z.mul (Pz q) m)) z) = Z.one) (b b' : Nat) (T : Int)
    (hT : Z.add (Z.add (e0 q x y) (Z.mul (b : Int) (Z.mul Q (Z.mul x x)))) (Z.neg (Z.mul Z.one (b' : Int))) = Z.mul (Pz q) T) :
    Gb q Q m x y z w b = mmul Z (gmB q Q m x y z w b b' T) (U 1 b' (q + 2)) := by
  apply m2_ext
  · show _ = Z.add (Z.mul (Gb q Q m x y z w b).m00 Z.one) (Z.mul _ Z.zero); lib_ring
  · show (Gb q Q m x y z w b).m01 = Z.add (Z.mul (Gb q Q m x y z w b).m00 (b' : Int)) (Z.mul _ (Pz q))
    calc (Gb q Q m x y z w b).m01
        = Z.add (Z.add (Z.mul (Gb q Q m x y z w b).m00 (b' : Int))
              (Z.mul (Z.add T (Z.neg (Z.mul (Z.mul m (Z.add (Z.add (Z.mul y z) (Z.neg (Z.mul (Z.mul (Z.mul Q x) (b : Int)) z)))
                (Z.neg (Z.mul (Z.mul (Pz q) y) z)))) (b' : Int)))) (Pz q)))
            (Z.add (Z.mul (Z.add (sub Z (Z.mul (Z.mul Q x) w) (Z.mul (Z.mul y (Z.mul (Pz q) m)) z)) (Z.neg Z.one)) (Z.neg (b' : Int)))
              (Z.add (Z.add (Z.add (e0 q x y) (Z.mul (b : Int) (Z.mul Q (Z.mul x x)))) (Z.neg (Z.mul Z.one (b' : Int))))
                (Z.neg (Z.mul (Pz q) T)))) := by
          simp only [Gb, gq, e0]; unfold sub; lib_ring
      _ = _ := by rw [h, hT]; simp only [gmB]; lib_ring
  · show _ = Z.add (Z.mul (Gb q Q m x y z w b).m10 Z.one) (Z.mul _ Z.zero); lib_ring
  · show (Gb q Q m x y z w b).m11 = Z.add (Z.mul (Gb q Q m x y z w b).m10 (b' : Int)) (Z.mul _ (Pz q))
    simp only [gmB, Gb, gq]; unfold sub; lib_ring

theorem det_Gb (h : sub Z (Z.mul (Z.mul Q x) w) (Z.mul (Z.mul y (Z.mul (Pz q) m)) z) = Z.one) (b : Nat) :
    LibHamSplit.det2 Z (Gb q Q m x y z w b) = Pz q := by
  calc LibHamSplit.det2 Z (Gb q Q m x y z w b)
      = Z.mul (Z.mul (sub Z (Z.mul (Z.mul Q x) w) (Z.mul (Z.mul y (Z.mul (Pz q) m)) z))
          (sub Z (Z.mul (Z.mul Q x) w) (Z.mul (Z.mul y (Z.mul (Pz q) m)) z))) (Pz q) := by
        simp only [LibHamSplit.det2, Gb, gq]; unfold sub; lib_ring
    _ = _ := by rw [h]; lib_ring

theorem gmB_G0 (h : sub Z (Z.mul (Z.mul Q x) w) (Z.mul (Z.mul y (Z.mul (Pz q) m)) z) = Z.one) (b b' : Nat) (T : Int)
    (hT : Z.add (Z.add (e0 q x y) (Z.mul (b : Int) (Z.mul Q (Z.mul x x)))) (Z.neg (Z.mul Z.one (b' : Int))) = Z.mul (Pz q) T) :
    G0 Z (Z.mul Q (Z.mul (Pz q) m)) (gmB q Q m x y z w b b' T) := by
  refine ⟨?_, ⟨sub Z (sub Z (Z.add (Z.mul (Z.mul z Z.one) w) (Z.mul (Z.mul (Z.mul Q w) w) Z.zero))
      (Z.mul (Z.mul (Z.mul z z) (b : Int)) (Z.mul (Pz q) m))) (Z.mul (Z.mul w (Pz q)) z), rfl⟩⟩
  have e := congrArg (LibHamSplit.det2 Z) (gmB_mul q Q m x y z w h b b' T hT)
  rw [det_mul, det_Gb q Q m x y z w h] at e
  have hdU : LibHamSplit.det2 Z (U 1 b' (q + 2)) = Pz q := by
    show Z.add (Z.mul Z.one (Pz q)) (Z.neg (Z.mul (b' : Int) Z.zero)) = Pz q; lib_ring
  rw [hdU] at e
  exact (LibHeckeSum.cancel 0 (q + 2) (hp0 q) _ _ (by
    show Z.mul (LibHamSplit.det2 Z (gmB q Q m x y z w b b' T)) (Pz q) = Z.mul Z.one (Pz q)
    rw [← e]; lib_ring))

/-- (Q x²)(Q w²) = 1 + p s. -/
theorem unit_xw (h : sub Z (Z.mul (Z.mul Q x) w) (Z.mul (Z.mul y (Z.mul (Pz q) m)) z) = Z.one) :
    Z.add (Z.mul (Z.mul Q (Z.mul x x)) (Z.mul Q (Z.mul w w)))
      (Z.neg (Z.mul (Pz q) (Z.add (Z.add (Z.mul (Z.mul y m) z) (Z.mul (Z.mul y m) z))
        (Z.mul (Pz q) (Z.mul (Z.mul (Z.mul y m) z) (Z.mul (Z.mul y m) z)))))) = Z.one := by
  calc _ = Z.add (Z.mul (sub Z (Z.mul (Z.mul Q x) w) (Z.mul (Z.mul y (Z.mul (Pz q) m)) z))
            (sub Z (Z.mul (Z.mul Q x) w) (Z.mul (Z.mul y (Z.mul (Pz q) m)) z)))
          (Z.mul (Z.add (sub Z (Z.mul (Z.mul Q x) w) (Z.mul (Z.mul y (Z.mul (Pz q) m)) z)) (Z.neg Z.one))
            (Z.add (Z.mul (Pz q) (Z.mul (Z.mul y m) z)) (Z.mul (Pz q) (Z.mul (Z.mul y m) z)))) := by
        unfold sub; lib_ring
    _ = _ := by rw [h]; lib_ring

theorem cnt_b (_h : sub Z (Z.mul (Z.mul Q x) w) (Z.mul (Z.mul y (Z.mul (Pz q) m)) z) = Z.one) (b : Nat)
    {R : Type} (K : CSemi R) : sum K (fun b' => indK K (rA q Q x y b b')) (rng (q + 2)) = K.one :=
  count_aff K q _ Z.one Z.one Z.zero (by lib_ring)

theorem cnt_b' (h : sub Z (Z.mul (Z.mul Q x) w) (Z.mul (Z.mul y (Z.mul (Pz q) m)) z) = Z.one) (b' : Nat)
    {R : Type} (K : CSemi R) : sum K (fun b => indK K (rA q Q x y b b')) (rng (q + 2)) = K.one := by
  have e : ∀ b, rA q Q x y b b' = LibIntDvdB.idvB (q + 2)
      (Z.add (Z.add (Z.mul Z.one (b' : Int)) (Z.neg (e0 q x y))) (Z.neg (Z.mul (Z.mul Q (Z.mul x x)) (b : Int)))) := fun b => by
    show LibIntDvdB.idvB (q + 2) _ = _
    rw [← idvB_neg (q + 2) (hp0 q)]
    congr
    lib_ring
  rw [sum_ext K _ _ (fun b => by rw [e b])]
  exact count_aff K q _ _ _ _ (unit_xw q Q m x y z w h)
end

section
variable {V : Type} (K : CRing V)

/-- **U_p commutes with W_Q** on Gamma_0(QM)-invariant f when M = p m. -/
theorem up_al (q : Nat) (Q m x y z w : Int)
    (h : sub Z (Z.mul (Z.mul Q x) w) (Z.mul (Z.mul y (Z.mul (Pz q) m)) z) = Z.one)
    (f : V × V → V) (hf : ∀ γ, G0 Z (Z.mul Q (Z.mul (Pz q) m)) γ → ∀ ω, f (actC K γ ω) = f ω) (ω : V × V) :
    Up K q (fun u => f (actC K (WQ Q (Z.mul (Pz q) m) x y z w) u)) ω
      = Up K q f (actC K (WQ Q (Z.mul (Pz q) m) x y z w) ω) := by
  unfold Up
  rw [sum_ext (toSemi K) _ (fun b => f (actC K (Gb q Q m x y z w b) (actC K (WQ Q (Z.mul (Pz q) m) x y z w) ω)))
    (fun b => by
      show f (actC K (WQ Q (Z.mul (Pz q) m) x y z w) (actC K (U 1 b (q + 2)) ω)) = _
      rw [← actC_mul, ← actC_mul, w_move q Q m x y z w h])]
  refine rel_sum (toSemi K) (rA q Q x y) (rng (q + 2)) (rng (q + 2)) _ _
    (fun b _ => cnt_b q Q m x y z w h b (toSemi K)) (fun b' _ => cnt_b' q Q m x y z w h b' (toSemi K)) (fun b b' hr => ?_)
  obtain ⟨T, hT⟩ := LibIntDvdB.idvB_sound _ _ hr
  rw [gmB_mul q Q m x y z w h b b' T hT, actC_mul, hf _ (gmB_G0 q Q m x y z w h b b' T hT)]
end

end LibTlatUpAL

#print axioms LibTlatUpAL.idvB_neg
#print axioms LibTlatUpAL.count_aff
#print axioms LibTlatUpAL.w_move
#print axioms LibTlatUpAL.gmB_mul
#print axioms LibTlatUpAL.det_Gb
#print axioms LibTlatUpAL.gmB_G0
#print axioms LibTlatUpAL.unit_xw
#print axioms LibTlatUpAL.cnt_b
#print axioms LibTlatUpAL.cnt_b'
#print axioms LibTlatUpAL.up_al
