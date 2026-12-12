/-
  lang/LucGauss — T43, cycle 514: f_d along ring maps, and the Gaussian evaluation (step K2 for r ≡ 1 mod 4).

    C_map, fd_map    a map preserving +, ·, −, 1 commutes with C_k and f_d
    gmap             (a, b) ↦ a + ιb from K[i] (Cyclo4.cyc4) to K preserves +, ·, −, 1 when ι² = −1
    gauss_root       ι² = −1, f_d(n + i) = (A, B) in K[i], A² + B² = 0 in a ring without zero divisors
                     ⇒ f_d(n + ι) = 0 or f_d(n − ι) = 0 in K
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.Cheb
import lang.Cyclo4

namespace Cheb

open FTAChain

theorem C_map {R S : Type} (K : DetChain.CRing R) (L : DetChain.CRing S) (φ : R → S)
    (hadd : ∀ a b, φ (K.add a b) = L.add (φ a) (φ b)) (hmul : ∀ a b, φ (K.mul a b) = L.mul (φ a) (φ b))
    (hneg : ∀ a, φ (K.neg a) = L.neg (φ a)) (hone : φ K.one = L.one) (s : R) :
    ∀ k, φ (C K s k) = C L (φ s) k ∧ φ (C K s (k + 1)) = C L (φ s) (k + 1)
  | 0 => ⟨by show φ (K.add K.one K.one) = L.add L.one L.one; rw [hadd, hone], rfl⟩
  | k + 1 => by
    obtain ⟨h0, h1⟩ := C_map K L φ hadd hmul hneg hone s k
    refine ⟨h1, ?_⟩
    show φ (K.add (K.mul s (C K s (k + 1))) (K.neg (C K s k))) = L.add (L.mul (φ s) (C L (φ s) (k + 1))) (L.neg (C L (φ s) k))
    rw [hadd, hmul, hneg, h0, h1]

theorem fd_map {R S : Type} (K : DetChain.CRing R) (L : DetChain.CRing S) (φ : R → S)
    (hadd : ∀ a b, φ (K.add a b) = L.add (φ a) (φ b)) (hmul : ∀ a b, φ (K.mul a b) = L.mul (φ a) (φ b))
    (hneg : ∀ a, φ (K.neg a) = L.neg (φ a)) (hone : φ K.one = L.one) (s : R) :
    ∀ d, φ (fd K s d) = fd L (φ s) d
  | 0 => hone
  | d + 1 => by
    show φ (K.add (fd K s d) (C K s (d + 1))) = L.add (fd L (φ s) d) (C L (φ s) (d + 1))
    rw [hadd, fd_map K L φ hadd hmul hneg hone s d, (C_map K L φ hadd hmul hneg hone s d).2]

variable {R : Type} (K : DetChain.CRing R)

def gmap (ι : R) (x : R × R) : R := K.add x.1 (K.mul ι x.2)

theorem gmap_mul (ι : R) (hι : K.mul ι ι = K.neg K.one) (x y : R × R) :
    gmap K ι ((Cyclo4.cyc4 K).mul x y) = K.mul (gmap K ι x) (gmap K ι y) := by
  show K.add (K.add (K.mul x.1 y.1) (K.neg (K.mul x.2 y.2))) (K.mul ι (K.add (K.mul x.1 y.2) (K.mul x.2 y.1))) = _
  show _ = K.mul (K.add x.1 (K.mul ι x.2)) (K.add y.1 (K.mul ι y.2))
  calc _ = K.add (K.mul (K.add x.1 (K.mul ι x.2)) (K.add y.1 (K.mul ι y.2)))
        (K.mul (K.mul x.2 y.2) (K.add (K.neg K.one) (K.neg (K.mul ι ι)))) := by lib_ring
    _ = _ := by rw [hι]; lib_ring

theorem gauss_root (hnz : ∀ a b : R, K.mul a b = K.zero → a = K.zero ∨ b = K.zero)
    (ι n : R) (hι : K.mul ι ι = K.neg K.one) (d : Nat)
    (h0 : K.add (K.mul (fd (Cyclo4.cyc4 K) (n, K.one) d).1 (fd (Cyclo4.cyc4 K) (n, K.one) d).1)
      (K.mul (fd (Cyclo4.cyc4 K) (n, K.one) d).2 (fd (Cyclo4.cyc4 K) (n, K.one) d).2) = K.zero) :
    fd K (K.add n ι) d = K.zero ∨ fd K (K.add n (K.neg ι)) d = K.zero := by
  have hι' : K.mul (K.neg ι) (K.neg ι) = K.neg K.one := by rw [← hι]; lib_ring
  have hadd : ∀ (j : R) (x y : R × R), gmap K j ((Cyclo4.cyc4 K).add x y) = K.add (gmap K j x) (gmap K j y) := fun j x y => by
    show K.add (K.add x.1 y.1) (K.mul j (K.add x.2 y.2)) = K.add (K.add x.1 (K.mul j x.2)) (K.add y.1 (K.mul j y.2)); lib_ring
  have hneg : ∀ (j : R) (x : R × R), gmap K j ((Cyclo4.cyc4 K).neg x) = K.neg (gmap K j x) := fun j x => by
    show K.add (K.neg x.1) (K.mul j (K.neg x.2)) = K.neg (K.add x.1 (K.mul j x.2)); lib_ring
  have hone : ∀ j : R, gmap K j (Cyclo4.cyc4 K).one = K.one := fun j => by
    show K.add K.one (K.mul j K.zero) = K.one; lib_ring
  have e1 := fd_map (Cyclo4.cyc4 K) K (gmap K ι) (hadd ι) (gmap_mul K ι hι) (hneg ι) (hone ι) (n, K.one) d
  have e2 := fd_map (Cyclo4.cyc4 K) K (gmap K (K.neg ι)) (hadd _) (gmap_mul K _ hι') (hneg _) (hone _) (n, K.one) d
  have g1 : gmap K ι (n, K.one) = K.add n ι := by show K.add n (K.mul ι K.one) = _; lib_ring
  have g2 : gmap K (K.neg ι) (n, K.one) = K.add n (K.neg ι) := by show K.add n (K.mul (K.neg ι) K.one) = _; lib_ring
  rw [g1] at e1; rw [g2] at e2
  generalize fd (Cyclo4.cyc4 K) (n, K.one) d = P at h0 e1 e2
  have hprod : K.mul (gmap K ι P) (gmap K (K.neg ι) P) = K.zero := by
    show K.mul (K.add P.1 (K.mul ι P.2)) (K.add P.1 (K.mul (K.neg ι) P.2)) = K.zero
    rw [← h0]
    calc _ = K.add (K.add (K.mul P.1 P.1) (K.mul P.2 P.2)) (K.mul (K.mul P.2 P.2) (K.add (K.neg (K.mul ι ι)) (K.neg K.one))) := by lib_ring
      _ = _ := by rw [hι]; lib_ring
  rcases hnz _ _ hprod with h | h
  · exact Or.inl (e1.symm.trans h)
  · exact Or.inr (e2.symm.trans h)

end Cheb

#print axioms Cheb.C_map
#print axioms Cheb.fd_map
#print axioms Cheb.gmap_mul
#print axioms Cheb.gauss_root
