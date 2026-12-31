/-
  lib/HDual.lean — T46 shared library: complete homogeneous sums and the e–h duality.

    hh l k       h_k(l)  by list recursion: h_k(c :: l) = h_k(l) + c·h_{k−1}(c :: l)
    hh_rec       h(c :: l) − c·sh h(c :: l) = h(l)
    esg          (−1)^i e_i(l);  esg_rec  esg(c :: l) = esg(l) − c·sh esg(l)
    duality      Σ_{i ≤ k} (−1)^i e_i(l) h_{k−i}(l) = [k = 0]
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymApp
import lib.EsymRev

namespace LibHDual
open DetChain LibRing LibNewton LibEsymApp LibEsymRev

variable {R : Type} (K : CRing R)

/-- h(c :: l) from g = h(l): H_0 = g 0, H_{k+1} = g (k+1) + c·H_k. -/
def hstep (c : R) (g : Nat → R) : Nat → R
  | 0 => g 0
  | k + 1 => K.add (g (k + 1)) (K.mul c (hstep c g k))

def delta0 : Nat → R
  | 0 => K.one
  | _ + 1 => K.zero

def hh : List R → Nat → R
  | [] => delta0 K
  | c :: l => hstep K c (hh l)

def esg (l : List R) (i : Nat) : R := K.mul (sg K i) (esym K l i)

theorem hh_zero : ∀ l : List R, hh K l 0 = K.one
  | [] => rfl
  | _ :: l => hh_zero l

theorem hh_rec (c : R) (l : List R) : ∀ k, K.add (hh K (c :: l) k) (K.neg (K.mul c (sh K (hh K (c :: l)) k))) = hh K l k
  | 0 => by rw [hh_zero, hh_zero]; show K.add K.one (K.neg (K.mul c K.zero)) = K.one; lib_ring
  | k + 1 => by show K.add (K.add (hh K l (k + 1)) (K.mul c (hstep K c (hh K l) k))) (K.neg (K.mul c (hstep K c (hh K l) k))) = _; lib_ring

theorem esg_rec (c : R) (l : List R) : ∀ i, esg K (c :: l) i = K.add (esg K l i) (K.neg (K.mul c (sh K (esg K l) i)))
  | 0 => by
    unfold esg; rw [esym_zero, esym_zero]
    show K.mul K.one K.one = K.add (K.mul K.one K.one) (K.neg (K.mul c K.zero)); lib_ring
  | i + 1 => by
    unfold esg
    show K.mul (K.mul (sg K i) (K.neg K.one)) (K.add (esym K l (i + 1)) (K.mul c (esym K l i)))
      = K.add (K.mul (K.mul (sg K i) (K.neg K.one)) (esym K l (i + 1))) (K.neg (K.mul c (K.mul (sg K i) (esym K l i))))
    lib_ring

/-- cv f (g − c·sh g) = cv f g − c·sh (cv f g). -/
theorem cv_shift_r (c : R) (f g : Nat → R) (k : Nat) :
    cv K f (fun j => K.add (g j) (K.neg (K.mul c (sh K g j)))) k = K.add (cv K f g k) (K.neg (K.mul c (sh K (cv K f g) k))) := by
  have e1 : ∀ j, K.add (g j) (K.neg (K.mul c (sh K g j))) = K.add (g j) (K.mul (K.neg c) (sh K g j)) := fun j => by lib_ring
  rw [cv_ext K k f f _ _ (fun _ => rfl) e1, cv_add_r, cv_smul_r]
  cases k with
  | zero => rw [cv_sh_r0]; show K.add _ (K.mul (K.neg c) K.zero) = K.add _ (K.neg (K.mul c K.zero)); lib_ring
  | succ k => rw [cv_sh_r]; show K.add _ (K.mul (K.neg c) (cv K f g k)) = K.add _ (K.neg (K.mul c (cv K f g k))); lib_ring

/-- cv (f − c·sh f) g = cv f g − c·sh (cv f g). -/
theorem cv_shift_l (c : R) (f g : Nat → R) (k : Nat) :
    cv K (fun i => K.add (f i) (K.neg (K.mul c (sh K f i)))) g k = K.add (cv K f g k) (K.neg (K.mul c (sh K (cv K f g) k))) := by
  have e1 : ∀ i, K.add (f i) (K.neg (K.mul c (sh K f i))) = K.add (f i) (K.mul (K.neg c) (sh K f i)) := fun i => by lib_ring
  rw [cv_ext K k _ _ g g e1 (fun _ => rfl), cv_add_l, cv_smul_l, cv_sh_l']
  lib_ring

/-- **e–h duality**: Σ_{i ≤ k} (−1)^i e_i h_{k−i} = [k = 0]. -/
theorem duality : ∀ (l : List R) (k : Nat), cv K (esg K l) (hh K l) k = delta0 K k
  | [], 0 => by show K.mul (K.mul K.one K.one) K.one = K.one; lib_ring
  | [], k + 1 => by
    show K.add (K.mul (esg K [] 0) (hh K [] (k + 1))) (cv K (fun i => esg K [] (i + 1)) (hh K []) k) = K.zero
    rw [cv_ext K k (fun i => esg K [] (i + 1)) (fun _ => K.zero) _ _ (fun i => by show K.mul _ K.zero = K.zero; lib_ring) (fun _ => rfl), cv_zero_l]
    show K.add (K.mul (K.mul K.one K.one) K.zero) K.zero = K.zero; lib_ring
  | c :: l, k => by
    rw [cv_ext K k (esg K (c :: l)) (fun i => K.add (esg K l i) (K.neg (K.mul c (sh K (esg K l) i)))) _ _ (esg_rec K c l) (fun _ => rfl),
      cv_shift_l]
    -- cv (esg l) h' − c·sh(cv (esg l) h') = cv (esg l) (h' − c sh h') = cv (esg l) (hh l)
    rw [← cv_shift_r, cv_ext K k _ _ _ (hh K l) (fun _ => rfl) (hh_rec K c l), duality l k]

end LibHDual

#print axioms LibHDual.hh_rec
#print axioms LibHDual.duality

#print axioms LibHDual.hh_zero
#print axioms LibHDual.esg_rec
#print axioms LibHDual.cv_shift_r
#print axioms LibHDual.cv_shift_l
