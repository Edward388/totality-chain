/-
  lib/JacobiPhi.lean — T46 shared library (G1673): Jacobi sums with values in ℤ[ζ_ℓ] have J(χ,λ)·J(χ̄,λ̄) = p
  (characters of 𝔽_p, p = k m + 1 prime ≠ ℓ = n + 2 prime, n ≥ 1), with no p-th roots of unity in ℤ[ζ_ℓ]:
  the identity is proved in residue fields that contain both μ_ℓ and μ_p (LibTwoRoots) and lifted (LibLiftZero).

    sum_one_len   Σ_{x ∈ l} 1 = castN |l|
    psi_*         the additive character x ↦ v^x of 𝔽_p in a field with v of order p
    geo_v_zero    Σ_{x ∈ 𝔽_p} v^x = 0
    red_J         ring maps carry Jacobi sums to Jacobi sums
    jacobi_phi    J(χ,λ)·J(χ̄,λ̄) = p in ℤ[ζ_ℓ]
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LiftZero
import lib.TwoRoots
import lib.JacobiNorm
import lib.CharSum
import lib.GaussSum
import lib.ConjProd
import lib.Jacobsthal

namespace LibJacobiPhi
open DetChain LibRing LibSum LibSemi LibTPoly LibKumFrob LibMonicQuot LibPhiRed LibHeckeHom LibMod LibLegSum LibGaussJacobi
  LibRootUnity

theorem sum_one_len {R A : Type} (K : CRing R) : ∀ l : List A, sum (toSemi K) (fun _ => K.one) l = castN K l.length
  | [] => rfl
  | _ :: l => by show K.add K.one (sum (toSemi K) (fun _ => K.one) l) = K.add K.one (castN K l.length); rw [sum_one_len K l]

section Field
variable (m : Nat) (hp : LibZp.Prime1 (LibEulerCrit.k m)) {T : Type} (G : LibKumTower.FFData T) (v : T)
  (hv : pw G.K v (LibEulerCrit.k m + 1) = G.K.one)
  (hvo : ∀ i, 0 < i → i < LibEulerCrit.k m + 1 → pw G.K v i ≠ G.K.one)

theorem psi_zero : LibGaussSum.zp m G.K v (znR (LibEulerCrit.k m)).zero = G.K.one := by
  show pw G.K v (md (LibEulerCrit.k m + 1) 0) = G.K.one
  rw [md_of_lt (pos (LibEulerCrit.k m)) (pos (LibEulerCrit.k m))]; rfl

include hvo in
theorem geo_v_zero (hv' : pw G.K v (LibEulerCrit.k m + 1) = G.K.one) :
    sum (toSemi G.K) (LibGaussSum.zp m G.K v) (allZN m) = G.K.zero := by
  unfold allZN
  rw [sum_map]
  have e : sum (toSemi G.K) (fun a => LibGaussSum.zp m G.K v (mk (LibEulerCrit.k m) a)) (rng (LibEulerCrit.k m + 1))
      = geoS G.K v (LibEulerCrit.k m + 1) := by
    refine sum_ext_mem (toSemi G.K) _ _ _ (fun i hi => ?_)
    show pw G.K v (md (LibEulerCrit.k m + 1) i) = _
    rw [md_of_lt (pos (LibEulerCrit.k m)) (LibBinom.mem_rng hi)]
  rw [e]
  have g := geo_mul G.K v (LibEulerCrit.k m + 1)
  rw [hv'] at g
  have hv1 : sub G.K v G.K.one ≠ G.K.zero := fun h => hvo 1 (Nat.succ_pos 0) (Nat.succ_lt_succ (Nat.succ_pos _)) (by
    show G.K.mul G.K.one v = G.K.one
    have : v = G.K.add (sub G.K v G.K.one) G.K.one := by unfold sub; lib_ring
    rw [this, h]; lib_ring)
  cases G.nozd _ _ (g.trans (by unfold sub; lib_ring)) with
  | inl h => exact absurd h hv1
  | inr h => exact h

include hp hvo hv in
theorem psi_nt (c : ZN (LibEulerCrit.k m)) (hc : c ≠ (znR (LibEulerCrit.k m)).zero) :
    sum (toSemi G.K) (fun x => LibGaussSum.zp m G.K v ((znR (LibEulerCrit.k m)).mul c x)) (allZN m) = G.K.zero := by
  rw [LibChar.char_sum_unit m hp G.K c hc (LibGaussSum.zp m G.K v)]
  exact geo_v_zero m G v hvo hv

end Field

section Red
variable {R E S : Type} (K : CRing R) (KE : CRing E) (L : CRing S) (els : List R) (ρ : E → S) (hρ : IsHom KE L ρ)

include hρ in
theorem red_J (χ l : R → E) : ρ (J K KE els χ l) = J K L els (fun x => ρ (χ x)) (fun x => ρ (l x)) := by
  unfold J
  rw [LibNormHom.hom_sum KE L ρ hρ]
  apply sum_ext (toSemi L); intro x
  exact hρ.2.2.2 _ _

end Red

variable (n : Nat)

/-- **J(χ,λ)·J(χ̄,λ̄) = p in ℤ[ζ_ℓ].** -/
theorem jacobi_phi (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2)) (m : Nat) (hp : LibZp.Prime1 (LibEulerCrit.k m))
    (hne : LibEulerCrit.k m + 1 ≠ n + 2) (χ χb l lb : ZN (LibEulerCrit.k m) → TP Int n)
    (hχ : ∀ x y, χ ((znR (LibEulerCrit.k m)).mul x y) = (phiR n).mul (χ x) (χ y))
    (hχb : ∀ x y, χb ((znR (LibEulerCrit.k m)).mul x y) = (phiR n).mul (χb x) (χb y))
    (hl' : ∀ x y, l ((znR (LibEulerCrit.k m)).mul x y) = (phiR n).mul (l x) (l y))
    (hlb : ∀ x y, lb ((znR (LibEulerCrit.k m)).mul x y) = (phiR n).mul (lb x) (lb y))
    (hχ0 : χ (znR (LibEulerCrit.k m)).zero = (phiR n).zero) (hχb0 : χb (znR (LibEulerCrit.k m)).zero = (phiR n).zero)
    (hl0 : l (znR (LibEulerCrit.k m)).zero = (phiR n).zero)
    (iχ : ∀ x, x ≠ (znR (LibEulerCrit.k m)).zero → (phiR n).mul (χ x) (χb x) = (phiR n).one)
    (il : ∀ x, x ≠ (znR (LibEulerCrit.k m)).zero → (phiR n).mul (l x) (lb x) = (phiR n).one)
    (sχb : sum (toSemi (phiR n)) χb (allZN m) = (phiR n).zero) (slb : sum (toSemi (phiR n)) lb (allZN m) = (phiR n).zero)
    (s1 : sum (toSemi (phiR n)) (fun x => (phiR n).mul (χ x) (l x)) (allZN m) = (phiR n).zero)
    (s2 : sum (toSemi (phiR n)) (fun x => (phiR n).mul (χb x) (lb x)) (allZN m) = (phiR n).zero) :
    (phiR n).mul (J (znR (LibEulerCrit.k m)) (phiR n) (allZN m) χ l) (J (znR (LibEulerCrit.k m)) (phiR n) (allZN m) χb lb)
      = sum (toSemi (phiR n)) (fun _ => (phiR n).one) (allZN m) := by
  have hP : LibPrimePow.Prime (LibEulerCrit.k m + 1) :=
    LibPrimeB.prime_of_prime1 (Nat.succ_le_succ (Nat.zero_le _)) hp
  refine LibLiftZero.lift_eq n hn hl _ _ (LibEulerCrit.k m + 1) (fun m' hp' hB hne' => ?_)
  have hner : LibEulerCrit.k m + 1 ≠ LibEulerCrit.k m' + 1 := fun e => by rw [e] at hB; exact Nat.lt_irrefl _ hB
  obtain ⟨T, G, hpG, ⟨w, hw, how⟩, ⟨v, hv, hvo⟩⟩ :=
    LibTwoRoots.two_roots m' hp' (n + 1) hl (fun e => hne' e.symm) (LibEulerCrit.k m) hP hner
  refine ⟨T, G, hpG, w, hw, how, fun j hj => ?_⟩
  obtain ⟨b, q, hab⟩ := LibConjProd.inv_ell n hl (j + 1) (Nat.succ_pos j) (Nat.succ_lt_succ hj)
  have hw1 : pw G.K w (j + 1) ≠ G.K.one := how (j + 1) (Nat.succ_pos j) (Nat.succ_lt_succ hj)
  have hwj : pw G.K (pw G.K w (j + 1)) (n + 2) = G.K.one := by
    rw [← LibEuler.pw_mul_r, Nat.mul_comm, LibEuler.pw_mul_r, hw]; exact LibFermat.pw_one G.K _
  have hρ := redP_hom G.K G.nozd n _ hwj hw1
  generalize redP G.K n (pw G.K w (j + 1)) = ρ at hρ ⊢
  have tr : ∀ (f : ZN (LibEulerCrit.k m) → TP Int n), sum (toSemi (phiR n)) f (allZN m) = (phiR n).zero →
      sum (toSemi G.K) (fun x => ρ (f x)) (allZN m) = G.K.zero := fun f hf => by
    rw [← LibNormHom.hom_sum (phiR n) G.K ρ hρ, hf]; exact hρ.1
  rw [hρ.2.2.2, red_J _ _ _ _ ρ hρ, red_J _ _ _ _ ρ hρ, LibNormHom.hom_sum (phiR n) G.K ρ hρ]
  have h10 : (znR (LibEulerCrit.k m)).one ≠ (znR (LibEulerCrit.k m)).zero := LibFpData.one_ne m
  have hq : sum (toSemi G.K) (fun _ => G.K.one) (allZN m) ≠ G.K.zero := fun h => by
    rw [sum_one_len, LibJac.len_allZN] at h
    obtain ⟨c, hc⟩ := LibIntDvdCast.castN_zero_dvd G.K G.p1 G.hp G.hch G.one_ne _ h
    rw [hpG] at hc
    cases hP.2 (LibEulerCrit.k m' + 1) ⟨c, by rw [hc, Nat.mul_comm]⟩ with
    | inl e => exact Nat.noConfusion (Nat.succ.inj e) |> fun h => absurd h (fun x => x)
    | inr e => exact hner e.symm
  have e1 : sum (toSemi G.K) (fun _ => ρ (phiR n).one) (allZN m) = sum (toSemi G.K) (fun _ => G.K.one) (allZN m) := by
    rw [hρ.2.1]
  rw [e1]
  exact LibJacobiNorm.jacobi_norm (znR (LibEulerCrit.k m)) G.K (allZN m) (LibFFInst.dist_allZN m) (LibFFInst.mem_allZN m)
    (LibGaussSum.zp m G.K v) (fun x y => (LibGaussSum.zpow_add m G.K v hv x y).symm) (psi_zero m G v)
    (psi_nt m hp G v hv hvo) (LibZp.zp_inv (LibEulerCrit.k m) hp) h10 G.nozd hq
    (fun x => ρ (χ x)) (fun x => ρ (χb x)) (fun x => ρ (l x)) (fun x => ρ (lb x))
    (fun x y => by show ρ (χ _) = _; rw [hχ, hρ.2.2.2]) (fun x y => by show ρ (χb _) = _; rw [hχb, hρ.2.2.2])
    (fun x y => by show ρ (l _) = _; rw [hl', hρ.2.2.2]) (fun x y => by show ρ (lb _) = _; rw [hlb, hρ.2.2.2])
    (by show ρ (χ _) = _; rw [hχ0, hρ.1]) (by show ρ (χb _) = _; rw [hχb0, hρ.1]) (by show ρ (l _) = _; rw [hl0, hρ.1])
    (fun x hx => by rw [← hρ.2.2.2, iχ x hx, hρ.2.1]) (fun x hx => by rw [← hρ.2.2.2, il x hx, hρ.2.1])
    (tr χb sχb) (tr lb slb)
    ((sum_ext (toSemi G.K) _ _ (fun x => (hρ.2.2.2 _ _).symm) (allZN m)).trans (tr _ s1))
    ((sum_ext (toSemi G.K) _ _ (fun x => (hρ.2.2.2 _ _).symm) (allZN m)).trans (tr _ s2))

end LibJacobiPhi

#print axioms LibJacobiPhi.sum_one_len
#print axioms LibJacobiPhi.psi_zero
#print axioms LibJacobiPhi.geo_v_zero
#print axioms LibJacobiPhi.psi_nt
#print axioms LibJacobiPhi.red_J
#print axioms LibJacobiPhi.jacobi_phi
