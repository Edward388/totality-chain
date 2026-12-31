/-
  lib/EsymConv.lean — T46 shared library, cycle 709 (G581): convolution of e_k (concatenated lists).

    rconv f g k   Σ_{i ≤ k} f i · g (k − i)   (subtraction-free recursion, ring-valued)
    rconv_add, rconv_mul, rconv_ext, rconv_one
    esym_conv     e_k(d₀ … d_{n+m−1}) = Σ_{a+b=k} e_a(d₀ … d_{n−1}) · e_b(d_n … d_{n+m−1})
  Lean 4 core only, no axioms.
-/
import lib.EsymMore

namespace LibEsymConv
open DetChain LibRing LibTriCoefAll LibEsymRec LibEsymMore

variable {R : Type} (K : CRing R)

def rconv (f g : Nat → R) : Nat → R
  | 0 => K.mul (f 0) (g 0)
  | k + 1 => K.add (K.mul (f 0) (g (k + 1))) (rconv (fun i => f (i + 1)) g k)

theorem rconv_ext (g : Nat → R) : ∀ (k : Nat) (f f' : Nat → R), (∀ i, f i = f' i) → rconv K f g k = rconv K f' g k
  | 0, f, f', h => by show K.mul (f 0) (g 0) = K.mul (f' 0) (g 0); rw [h 0]
  | k + 1, f, f', h => by
    show K.add (K.mul (f 0) (g (k + 1))) (rconv K _ g k) = K.add (K.mul (f' 0) (g (k + 1))) (rconv K _ g k)
    rw [h 0, rconv_ext g k _ _ (fun i => h (i + 1))]

theorem rconv_add (g : Nat → R) : ∀ (k : Nat) (f f' : Nat → R),
    rconv K (fun i => K.add (f i) (f' i)) g k = K.add (rconv K f g k) (rconv K f' g k)
  | 0, f, f' => by show K.mul (K.add (f 0) (f' 0)) (g 0) = K.add (K.mul (f 0) (g 0)) (K.mul (f' 0) (g 0)); lib_ring
  | k + 1, f, f' => by
    show K.add (K.mul (K.add (f 0) (f' 0)) (g (k + 1))) (rconv K (fun i => K.add (f (i + 1)) (f' (i + 1))) g k)
      = K.add (K.add (K.mul (f 0) (g (k + 1))) (rconv K _ g k)) (K.add (K.mul (f' 0) (g (k + 1))) (rconv K _ g k))
    rw [rconv_add g k (fun i => f (i + 1)) (fun i => f' (i + 1))]
    generalize rconv K (fun i => f (i + 1)) g k = a; generalize rconv K (fun i => f' (i + 1)) g k = b
    generalize f 0 = x; generalize f' 0 = y; generalize g (k + 1) = z; lib_ring

theorem rconv_mul (c : R) (g : Nat → R) : ∀ (k : Nat) (f : Nat → R), rconv K (fun i => K.mul c (f i)) g k = K.mul c (rconv K f g k)
  | 0, f => by show K.mul (K.mul c (f 0)) (g 0) = K.mul c (K.mul (f 0) (g 0)); lib_ring
  | k + 1, f => by
    show K.add (K.mul (K.mul c (f 0)) (g (k + 1))) (rconv K (fun i => K.mul c (f (i + 1))) g k)
      = K.mul c (K.add (K.mul (f 0) (g (k + 1))) (rconv K _ g k))
    rw [rconv_mul c g k (fun i => f (i + 1))]
    generalize rconv K (fun i => f (i + 1)) g k = a; generalize f 0 = x; generalize g (k + 1) = z; lib_ring

theorem rconv_zero_left (g : Nat → R) : ∀ (k : Nat) (f : Nat → R), (∀ i, f i = K.zero) → rconv K f g k = K.zero
  | 0, f, h => by show K.mul (f 0) (g 0) = K.zero; rw [h 0]; generalize g 0 = x; lib_ring
  | k + 1, f, h => by
    show K.add (K.mul (f 0) (g (k + 1))) (rconv K _ g k) = K.zero
    rw [h 0, rconv_zero_left g k _ (fun i => h (i + 1))]; generalize g (k + 1) = x; lib_ring

theorem rconv_extg (f : Nat → R) : ∀ (k : Nat) (g g' : Nat → R), (∀ i, g i = g' i) → rconv K f g k = rconv K f g' k
  | 0, g, g', h => by show K.mul (f 0) (g 0) = K.mul (f 0) (g' 0); rw [h 0]
  | k + 1, g, g', h => by
    show K.add (K.mul (f 0) (g (k + 1))) (rconv K _ g k) = K.add (K.mul (f 0) (g' (k + 1))) (rconv K _ g' k)
    rw [h (k + 1), rconv_extg (fun i => f (i + 1)) k g g' h]

/-- If f = (1, 0, 0, …), then rconv f g k = g k. -/
theorem rconv_one (g : Nat → R) (f : Nat → R) (h0 : f 0 = K.one) (h1 : ∀ i, f (i + 1) = K.zero) : ∀ k, rconv K f g k = g k
  | 0 => by show K.mul (f 0) (g 0) = g 0; rw [h0]; generalize g 0 = x; lib_ring
  | k + 1 => by
    show K.add (K.mul (f 0) (g (k + 1))) (rconv K _ g k) = g (k + 1)
    rw [h0, rconv_zero_left K g k _ h1]; generalize g (k + 1) = x; lib_ring

/-- **Convolution of e_k.** -/
theorem esym_conv (m : Nat) : ∀ (n k : Nat) (d : Nat → R),
    esym K (n + m) k d = rconv K (fun a => esym K n a d) (fun b => esym K m b (fun i => d (n + i))) k
  | 0, k, d => by
    rw [rconv_one K _ _ (esym_zero K 0 d) (fun i => esym_empty K i d), Nat.zero_add]
    exact esym_congr K m k _ _ (fun i => by rw [Nat.zero_add])
  | n + 1, 0, d => by
    show esym K (n + 1 + m) 0 d = K.mul (esym K (n + 1) 0 d) (esym K m 0 _)
    rw [esym_zero, esym_zero, esym_zero]; lib_ring
  | n + 1, k + 1, d => by
    rw [Nat.succ_add, esym_succ, esym_conv m n (k + 1), esym_conv m n k]
    have hg : ∀ b, esym K m b (fun i => d (n + i + 1)) = esym K m b (fun i => d (n + 1 + i)) :=
      fun b => esym_congr K m b _ _ (fun i => by rw [Nat.succ_add])
    let g2 : Nat → R := fun b => esym K m b (fun i => d (n + 1 + i))
    rw [rconv_extg K _ (k + 1) _ g2 hg, rconv_extg K _ k _ g2 hg]
    show K.add (K.add (K.mul (esym K n 0 (fun i => d (i + 1))) (g2 (k + 1))) (rconv K (fun i => esym K n (i + 1) (fun i => d (i + 1))) g2 k))
        (K.mul (d 0) (rconv K (fun a => esym K n a (fun i => d (i + 1))) g2 k))
      = K.add (K.mul (esym K (n + 1) 0 d) (g2 (k + 1))) (rconv K (fun i => esym K (n + 1) (i + 1) d) g2 k)
    rw [rconv_ext K g2 k (fun i => esym K (n + 1) (i + 1) d)
      (fun i => K.add (esym K n (i + 1) (fun i => d (i + 1))) (K.mul (d 0) (esym K n i (fun i => d (i + 1))))) (fun i => esym_succ K n i d),
      rconv_add, rconv_mul, esym_zero, esym_zero]
    generalize g2 (k + 1) = x
    generalize rconv K (fun i => esym K n (i + 1) (fun i => d (i + 1))) g2 k = a
    generalize rconv K (fun a => esym K n a (fun i => d (i + 1))) g2 k = b
    generalize d 0 = y; lib_ring

end LibEsymConv

#print axioms LibEsymConv.esym_conv

#print axioms LibEsymConv.rconv_ext
#print axioms LibEsymConv.rconv_add
#print axioms LibEsymConv.rconv_mul
#print axioms LibEsymConv.rconv_zero_left
#print axioms LibEsymConv.rconv_extg
#print axioms LibEsymConv.rconv_one
