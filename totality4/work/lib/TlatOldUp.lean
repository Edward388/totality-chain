/-
  lib/TlatOldUp.lean — T46 shared library: U_p commutes with B_d for d prime to p, and the B_d-image ("oldform")
  predicate lib/TlatOldAL.OldBd is closed under U_p when p divides the level.
  diag(d, 1) U_b = T^t U_{b'} diag(d, 1) exactly when d b − b' = p t; with d a' = 1 + p s this pairs b ↔ b' one to one
  (lib/TlatUpAL.count_aff).
    bd_ub          diag(d,1) U_b = T^t U_{b'} diag(d,1)
    up_bd_comm     g invariant under every T^t ⇒ U_p (B_d g) = B_d (U_p g)
    old_up         OldBd N d f, p | N ⇒ OldBd N d (U_p f)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatUpAL
import lib.TlatOldTn

namespace LibTlatOldUp
open DetChain LibRing LibHamSplit LibSL2Elem LibSL2Z LibSum LibSemi LibLegSum LibRelSum LibHeckeLattice LibGamma0
  LibHeckeAct LibTlatBd LibTlatUp LibTlatUpAL LibTlatOldAL LibTlatOldTn

theorem bd_ub (q d : Nat) (b b' : Nat) (t : Int)
    (ht : Z.add (Z.mul (d : Int) (b : Int)) (Z.neg (b' : Int)) = Z.mul ((q + 2 : Nat) : Int) t) :
    mmul Z (U d 0 1) (U 1 b (q + 2)) = mmul Z (e12 Z t) (mmul Z (U 1 b' (q + 2)) (U d 0 1)) := by
  rw [show U d 0 1 = (⟨(d : Int), Z.zero, Z.zero, Z.one⟩ : M2 Int) from rfl,
    show U 1 b (q + 2) = (⟨Z.one, (b : Int), Z.zero, ((q + 2 : Nat) : Int)⟩ : M2 Int) from rfl,
    show U 1 b' (q + 2) = (⟨Z.one, (b' : Int), Z.zero, ((q + 2 : Nat) : Int)⟩ : M2 Int) from rfl]
  apply m2_ext
  · show Z.add (Z.mul (d : Int) Z.one) (Z.mul Z.zero Z.zero)
      = Z.add (Z.mul Z.one (Z.add (Z.mul Z.one (d : Int)) (Z.mul (b' : Int) Z.zero))) (Z.mul t (Z.add (Z.mul Z.zero (d : Int)) (Z.mul ((q + 2 : Nat) : Int) Z.zero)))
    lib_ring
  · show Z.add (Z.mul (d : Int) (b : Int)) (Z.mul Z.zero ((q + 2 : Nat) : Int))
      = Z.add (Z.mul Z.one (Z.add (Z.mul Z.one Z.zero) (Z.mul (b' : Int) Z.one))) (Z.mul t (Z.add (Z.mul Z.zero Z.zero) (Z.mul ((q + 2 : Nat) : Int) Z.one)))
    calc _ = Z.add (Z.add (Z.mul (d : Int) (b : Int)) (Z.neg (b' : Int))) (b' : Int) := by lib_ring
      _ = _ := by rw [ht]; lib_ring
  · show Z.add (Z.mul Z.zero Z.one) (Z.mul Z.one Z.zero)
      = Z.add (Z.mul Z.zero (Z.add (Z.mul Z.one (d : Int)) (Z.mul (b' : Int) Z.zero))) (Z.mul Z.one (Z.add (Z.mul Z.zero (d : Int)) (Z.mul ((q + 2 : Nat) : Int) Z.zero)))
    lib_ring
  · show Z.add (Z.mul Z.zero (b : Int)) (Z.mul Z.one ((q + 2 : Nat) : Int))
      = Z.add (Z.mul Z.zero (Z.add (Z.mul Z.one Z.zero) (Z.mul (b' : Int) Z.one))) (Z.mul Z.one (Z.add (Z.mul Z.zero Z.zero) (Z.mul ((q + 2 : Nat) : Int) Z.one)))
    lib_ring

/-- The relation b ~ b': p | d b − b'. -/
def rD (q d : Nat) (b b' : Nat) : Bool :=
  LibIntDvdB.idvB (q + 2) (Z.add (Z.mul (d : Int) (b : Int)) (Z.neg (Z.mul Z.one (b' : Int))))

theorem cnt_d (q d b : Nat) {R : Type} (K : CSemi R) : sum K (fun b' => indK K (rD q d b b')) (rng (q + 2)) = K.one :=
  count_aff K q _ Z.one Z.one Z.zero (by lib_ring)

theorem cnt_d' (q d : Nat) (a' s : Int) (hd : Z.add (Z.mul (d : Int) a') (Z.neg (Z.mul ((q + 2 : Nat) : Int) s)) = Z.one)
    (b' : Nat) {R : Type} (K : CSemi R) : sum K (fun b => indK K (rD q d b b')) (rng (q + 2)) = K.one := by
  have e : ∀ b, rD q d b b' = LibIntDvdB.idvB (q + 2) (Z.add (Z.mul Z.one (b' : Int)) (Z.neg (Z.mul (d : Int) (b : Int)))) :=
    fun b => by
      show LibIntDvdB.idvB (q + 2) _ = _
      rw [← LibTlatUpAL.idvB_neg (q + 2) (hp0 q)]
      exact congrArg (LibIntDvdB.idvB (q + 2)) (by lib_ring)
  rw [sum_ext K _ _ (fun b => by rw [e b])]
  exact count_aff K q _ _ _ _ hd

section
variable {V : Type} (K : CRing V)

/-- **U_p and B_d commute** (d a' ≡ 1 mod p) on functions invariant under every T^t. -/
theorem up_bd_comm (q d : Nat) (a' s : Int) (hd : Z.add (Z.mul (d : Int) a') (Z.neg (Z.mul ((q + 2 : Nat) : Int) s)) = Z.one)
    (g : V × V → V) (hgT : ∀ t ω, g (actC K (e12 Z t) ω) = g ω) (ω : V × V) :
    Up K q (Bd K d g) ω = Bd K d (Up K q g) ω := by
  show sum (toSemi K) (fun b => g (actC K (U d 0 1) (actC K (U 1 b (q + 2)) ω))) (rng (q + 2))
    = sum (toSemi K) (fun b' => g (actC K (U 1 b' (q + 2)) (actC K (U d 0 1) ω))) (rng (q + 2))
  refine rel_sum (toSemi K) (rD q d) (rng (q + 2)) (rng (q + 2)) _ _
    (fun b _ => cnt_d q d b (toSemi K)) (fun b' _ => cnt_d' q d a' s hd b' (toSemi K)) (fun b b' hr => ?_)
  obtain ⟨t, ht⟩ := LibIntDvdB.idvB_sound _ _ hr
  have ht' : Z.add (Z.mul (d : Int) (b : Int)) (Z.neg (b' : Int)) = Z.mul ((q + 2 : Nat) : Int) t := by
    rw [← ht]; lib_ring
  show g (actC K (U d 0 1) (actC K (U 1 b (q + 2)) ω)) = g (actC K (U 1 b' (q + 2)) (actC K (U d 0 1) ω))
  rw [← actC_mul, bd_ub q d b b' t ht', actC_mul, hgT, actC_mul]
/-- **Oldforms are closed under U_p** when p | N and d is invertible mod p. -/
theorem old_up (Nl d q : Nat) (hpN : (q + 2) ∣ Nl) (a' s : Int)
    (hd : Z.add (Z.mul (d : Int) a') (Z.neg (Z.mul ((q + 2 : Nat) : Int) s)) = Z.one)
    (f : V × V → V) (hf : OldBd K (Nl : Int) d f) : OldBd K (Nl : Int) d (Up K q f) := by
  obtain ⟨g, hg, e⟩ := hf
  refine ⟨Up K q g, fun γ hγ ω => up_G0 K Nl q hpN g hg γ hγ ω, fun ω => ?_⟩
  have e' : Up K q f ω = Up K q (Bd K d g) ω :=
    sum_ext (toSemi K) _ _ (fun b => by
      show f (actC K (U 1 b (q + 2)) ω) = Bd K d g (actC K (U 1 b (q + 2)) ω)
      exact e _) _
  rw [e']
  exact up_bd_comm K q d a' s hd g (fun t ω => hg _ (e12_G0 (Nl : Int) t) ω) ω
end

end LibTlatOldUp

#print axioms LibTlatOldUp.bd_ub
#print axioms LibTlatOldUp.cnt_d
#print axioms LibTlatOldUp.cnt_d'
#print axioms LibTlatOldUp.up_bd_comm
#print axioms LibTlatOldUp.old_up
