/-
  lib/DetPolyMap.lean — T46 shared library: the characteristic polynomial commutes with ring maps (agent1 LGL
  TowerExists: compute cpoly of an integer matrix in Int by evaluation, then cast it to any ring).
  φ : R → S preserving +, ·, −, 0, 1:
    map_addP, map_mulC, map_mulP, map_sumP, map_sg, map_idM
    map_detP      (detP P).map φ = detP (P.map φ)
    map_cpoly     (cpoly A).map φ = cpoly (φ ∘ A)
    castZ_hom     castZ : Int → R is such a map (intR to K)
    int_zero_test integer matrix A with cpoly over Int equal to 0^j ++ (c :: q), α a root of det(xI − castZ A),
                  castZ c ∉ t^N R, α ≡ a (mod t^N)  ⇒  (α = 0 ↔ a ∈ t^N R)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.DetPolyList
import lib.RootZeroHom
import lib.CastZ
import lib.IntRing

namespace LibDetPolyMap
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibPoly LibDetTrick LibDetPolyList

variable {R S : Type} (K : CRing R) (L : CRing S) (φ : R → S)
  (hadd : ∀ a b, φ (K.add a b) = L.add (φ a) (φ b)) (hmul : ∀ a b, φ (K.mul a b) = L.mul (φ a) (φ b))
  (hneg : ∀ a, φ (K.neg a) = L.neg (φ a)) (hzero : φ K.zero = L.zero) (hone : φ K.one = L.one)

theorem sumP_ext {T : Type} (M : CRing T) {A : Type} (f g : A → List T) (h : ∀ a, f a = g a) :
    ∀ l, sumP M f l = sumP M g l
  | [] => rfl
  | a :: l => by
    show addP M (f a) (sumP M f l) = addP M (g a) (sumP M g l)
    rw [h a, sumP_ext M f g h l]

include hadd in
theorem map_addP : ∀ p q : List R, (addP K p q).map φ = addP L (p.map φ) (q.map φ)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: p, b :: q => by
    show φ (K.add a b) :: (addP K p q).map φ = L.add (φ a) (φ b) :: addP L (p.map φ) (q.map φ)
    rw [hadd, map_addP p q]

include hmul in
theorem map_mulC (c : R) : ∀ p : List R, (mulC K c p).map φ = mulC L (φ c) (p.map φ)
  | [] => rfl
  | a :: p => by
    show φ (K.mul c a) :: (mulC K c p).map φ = L.mul (φ c) (φ a) :: mulC L (φ c) (p.map φ)
    rw [hmul, map_mulC c p]

include hadd hmul hzero in
theorem map_mulP : ∀ p q : List R, (mulP K p q).map φ = mulP L (p.map φ) (q.map φ)
  | [], _ => rfl
  | a :: p, q => by
    show (addP K (mulC K a q) (K.zero :: mulP K p q)).map φ = addP L (mulC L (φ a) (q.map φ)) (L.zero :: mulP L (p.map φ) (q.map φ))
    rw [map_addP K L φ hadd, map_mulC K L φ hmul]
    show addP L (mulC L (φ a) (q.map φ)) (φ K.zero :: (mulP K p q).map φ) = _
    rw [hzero, map_mulP p q]

include hadd in
theorem map_sumP {A : Type} (f : A → List R) : ∀ l, (sumP K f l).map φ = sumP L (fun a => (f a).map φ) l
  | [] => rfl
  | a :: l => by
    show (addP K (f a) (sumP K f l)).map φ = addP L ((f a).map φ) (sumP L (fun a => (f a).map φ) l)
    rw [map_addP K L φ hadd, map_sumP f l]

include hmul hneg hone in
theorem map_sg (j : Nat) : φ (sg K j) = sg L j := by
  show φ (pw K (K.neg K.one) j) = pw L (L.neg L.one) j
  rw [LibRootZeroHom.hom_pw K L φ hmul hone, hneg, hone]

include hzero hone in
theorem map_idM (i j : Nat) : φ (idM K i j) = idM L i j := by
  show φ (cond (decide (i = j)) K.one K.zero) = cond (decide (i = j)) L.one L.zero
  cases decide (i = j) with
  | true => exact hone
  | false => exact hzero

include hadd hmul hneg hzero hone in
theorem map_detP : ∀ (n : Nat) (Pm : Nat → Nat → List R), (detP K n Pm).map φ = detP L n (fun i j => (Pm i j).map φ)
  | 0, _ => by show [φ K.one] = [L.one]; rw [hone]
  | n + 1, Pm => by
    show (sumP K (fun j => mulP K (mulC K (sg K j) (Pm 0 j)) (detP K n (minorP Pm j))) (rng (n + 1))).map φ
      = sumP L (fun j => mulP L (mulC L (sg L j) ((Pm 0 j).map φ)) (detP L n (minorP (fun i j => (Pm i j).map φ) j))) (rng (n + 1))
    rw [map_sumP K L φ hadd]
    refine sumP_ext L _ _ (fun j => ?_) _
    show (mulP K (mulC K (sg K j) (Pm 0 j)) (detP K n (minorP Pm j))).map φ = _
    rw [map_mulP K L φ hadd hmul hzero, map_mulC K L φ hmul, map_sg K L φ hmul hneg hone, map_detP n (minorP Pm j)]
    rfl

theorem detP_ext {T : Type} (M : CRing T) : ∀ (n : Nat) (Pa Qa : Nat → Nat → List T), (∀ i j, Pa i j = Qa i j) →
    detP M n Pa = detP M n Qa
  | 0, _, _, _ => rfl
  | n + 1, Pa, Qa, h => by
    show sumP M (fun j => mulP M (mulC M (sg M j) (Pa 0 j)) (detP M n (minorP Pa j))) (rng (n + 1))
      = sumP M (fun j => mulP M (mulC M (sg M j) (Qa 0 j)) (detP M n (minorP Qa j))) (rng (n + 1))
    refine sumP_ext M _ _ (fun j => ?_) _
    show mulP M (mulC M (sg M j) (Pa 0 j)) (detP M n (minorP Pa j)) = mulP M (mulC M (sg M j) (Qa 0 j)) (detP M n (minorP Qa j))
    rw [h 0 j, detP_ext M n (minorP Pa j) (minorP Qa j) (fun i k => h _ _)]

include hadd hmul hneg hzero hone in
/-- **The characteristic polynomial commutes with ring maps.** -/
theorem map_cpoly (n : Nat) (A : Nat → Nat → R) : (cpoly K n A).map φ = cpoly L n (fun i j => φ (A i j)) := by
  unfold cpoly
  rw [map_detP K L φ hadd hmul hneg hzero hone]
  exact detP_ext L n _ _ (fun i j => by
    show [φ (K.neg (A i j)), φ (idM K i j)] = [L.neg (φ (A i j)), idM L i j]
    rw [hneg, map_idM K L φ hzero hone])

include hzero in
theorem map_zeros_app (q : List R) : ∀ j, (zeros K j ++ q).map φ = zeros L j ++ q.map φ
  | 0 => rfl
  | j + 1 => by
    show φ K.zero :: (zeros K j ++ q).map φ = L.zero :: (zeros L j ++ q.map φ)
    rw [hzero, map_zeros_app q j]

/-- **Zero test for an integer matrix**: compute cpoly over Int as 0^j ++ (c :: q); in any ring without zero
    divisors a root α of det(xI − castZ A) with castZ c ∉ t^N R is decided by one approximation. -/
theorem int_zero_test (hK : NoZD K) (t : R) (N n j : Nat) (A : Nat → Nat → Int) (c : Int) (q : List Int) (α a : R)
    (hcp : cpoly LibInt.intR n A = zeros LibInt.intR j ++ (c :: q))
    (hroot : det K n (shiftM K α (fun i k => castZ K (A i k))) = K.zero)
    (hc : ¬ LibFrobLift.Div K t N (castZ K c)) (happ : LibFrobLift.Div K t N (K.add α (K.neg a))) :
    α = K.zero ↔ LibFrobLift.Div K t N a := by
  have hm := map_cpoly LibInt.intR K (castZ K) (fun x y => LibCastZ.castZ_add K x y) (fun x y => LibCastZ.castZ_mul K x y)
    (fun x => LibCastZ.castZ_neg K x) rfl (by show K.add K.one K.zero = K.one; lib_ring) n A
  rw [hcp, map_zeros_app LibInt.intR K (castZ K) rfl] at hm
  exact cpoly_zero_test K hK t N n j _ (castZ K c) α a (q.map (castZ K)) hm.symm hroot hc happ

/-- the matrix [[0, 2], [1, 0]] (eigenvalue √2). -/
def demoA (i k : Nat) : Int := cond (Nat.beq i 0) (cond (Nat.beq k 1) 2 0) (cond (Nat.beq k 0) 1 0)

/-- **Its characteristic polynomial computed over Int: x² − 2.** -/
theorem demo_cpoly : cpoly LibInt.intR 2 demoA = zeros LibInt.intR 0 ++ [-2, 0, 1] := by decide

end LibDetPolyMap

#print axioms LibDetPolyMap.sumP_ext
#print axioms LibDetPolyMap.map_addP
#print axioms LibDetPolyMap.map_mulC
#print axioms LibDetPolyMap.map_mulP
#print axioms LibDetPolyMap.map_sumP
#print axioms LibDetPolyMap.map_sg
#print axioms LibDetPolyMap.map_idM
#print axioms LibDetPolyMap.map_detP
#print axioms LibDetPolyMap.detP_ext
#print axioms LibDetPolyMap.map_cpoly
#print axioms LibDetPolyMap.map_zeros_app
#print axioms LibDetPolyMap.int_zero_test
#print axioms LibDetPolyMap.demo_cpoly
