/-
  lang/SCBFourSg — SC_MAP step S11-B6 (Fourier route): the signed Fourier map on the exterior model with g factors.
  Following the computation work/data/sc/fourexp_test.py (exp(θ) sends e_s to (−1)^(g + Σ s_i) e'_(φ s), φ digitwise
  0 ↔ 3, 1 ↔ 2), the map F e_s = ε(s) e_(φ s) with ε(s) = Π_i ε(s_i), ε(0) = ε(2) = −1, ε(1) = ε(3) = 1, satisfies
      F L F = (−1)^(g − 1) Λ        on valid digit lists                                   (fourS_conj)
  so the dual Lefschetz operator is, up to sign, the conjugate of L by the Fourier map itself (with its signs and the
  swap of x and y on H^1), not only by the unsigned digit map of lang/SCBExtFour. B6 stays open: what remains is the
  algebraicity of exp(θ) (the Chern character of the Poincare bundle).
    bx, ep, ph, phs, par, cn, pg, sgn, Fs, B1, B2, B3, cn_bx, cn_cn, cn_add, cn_zero, aL_cn, Lg_cn, ph_ph, phs_phs,
    epd_pair, par_pair, sgn_succ, piece1, fourS_conj
  Lean 4 core plus lang/SCBExtFour; proofs by hand (lib_ring), no axioms.
-/
import lang.SCBExtFour

namespace SCBFourSg

open DetChain LibRing SCBExtSl2 SCBExtEnc SCBExtNat

/-- exclusive or. -/
def bx : Bool → Bool → Bool
  | true, true => false
  | true, false => true
  | false, true => true
  | false, false => false

/-- the sign of a digit: true for digits 0 and 2. -/
def ep : Nat → Bool
  | 0 => true
  | 1 => false
  | 2 => true
  | 3 => false
  | _ + 4 => false

/-- the digit map 0 ↔ 3, 1 ↔ 2. -/
def ph : Nat → Nat
  | 0 => 3
  | 1 => 2
  | 2 => 1
  | 3 => 0
  | n + 4 => n + 4

def phs : List Nat → List Nat
  | [] => []
  | d :: t => ph d :: phs t

/-- the parity of the sign ε(s). -/
def par : List Nat → Bool
  | [] => false
  | d :: t => bx (ep d) (par t)

/-- parity of g. -/
def pg : Nat → Bool
  | 0 => false
  | g + 1 => bx true (pg g)

/-- the sign of F L F against Λ: (−1)^(g − 1). -/
def sgn : Nat → Bool
  | 0 => true
  | g + 1 => pg g

theorem B1 : ∀ a P e S : Bool, bx (bx (bx (bx a P) e) P) S = bx (bx a e) S := by
  intro a P e S
  cases a <;> cases P <;> cases e <;> cases S <;> rfl

theorem B2 : ∀ P Q : Bool, bx (bx false P) (bx false Q) = bx P Q := by
  intro P Q
  cases P <;> cases Q <;> rfl

theorem B3 : ∀ a P e Q : Bool, bx (bx a P) (bx e Q) = bx (bx a e) (bx P Q) := by
  intro a P e Q
  cases a <;> cases P <;> cases e <;> cases Q <;> rfl

theorem ph_ph : ∀ d, ph (ph d) = d
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | _ + 4 => rfl

theorem phs_phs : ∀ s, phs (phs s) = s
  | [] => rfl
  | d :: t => by
    show ph (ph d) :: phs (phs t) = d :: t
    rw [ph_ph d, phs_phs t]

theorem epd_pair : ∀ d, d < 4 → bx (ep (ph d)) (ep d) = true
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | n + 4, h => (lt4_absurd n h).elim

theorem par_pair : ∀ g t, Valid g t → bx (par (phs t)) (par t) = pg g
  | 0, [], _ => rfl
  | 0, _ :: _, h => False.elim h
  | _ + 1, [], h => False.elim h
  | g + 1, d :: t, h => by
    have h' : d < 4 ∧ Valid g t := h
    show bx (bx (ep (ph d)) (par (phs t))) (bx (ep d) (par t)) = bx true (pg g)
    rw [B3, epd_pair d h'.1, par_pair g t h'.2]

theorem sgn_succ : ∀ g, bx true (sgn g) = pg g
  | 0 => rfl
  | _ + 1 => rfl

section
variable {R : Type} (K : CRing R)

/-- conditional negation. -/
def cn : Bool → R → R
  | true, x => K.neg x
  | false, x => x

/-- the signed Fourier map on coefficient functions: (F f)(t) = ε(φ t) f(φ t). -/
def Fs (f : List Nat → R) (t : List Nat) : R := cn K (par (phs t)) (f (phs t))

theorem nn (x : R) : x = K.neg (K.neg x) := by lib_ring

theorem cn_bx : ∀ (a b : Bool) (x : R), cn K (bx a b) x = cn K a (cn K b x)
  | true, true, x => nn K x
  | true, false, _ => rfl
  | false, true, _ => rfl
  | false, false, _ => rfl

theorem cn_cn : ∀ (p : Bool) (x : R), cn K p (cn K p x) = x
  | true, x => (nn K x).symm
  | false, _ => rfl

theorem nadd (x y : R) : K.neg (K.add x y) = K.add (K.neg x) (K.neg y) := by lib_ring

theorem nzero : K.neg K.zero = K.zero := by lib_ring

theorem cn_add : ∀ (p : Bool) (x y : R), cn K p (K.add x y) = K.add (cn K p x) (cn K p y)
  | true, x, y => nadd K x y
  | false, _, _ => rfl

theorem cn_zero : ∀ p : Bool, cn K p K.zero = K.zero
  | true => nzero K
  | false => rfl

theorem aL_cn (f : List Nat → R) (p : Bool) : ∀ d t, aL K (fun u => cn K p (f u)) d t = cn K p (aL K f d t)
  | 0, _ => (cn_zero K p).symm
  | 1, _ => (cn_zero K p).symm
  | 2, _ => (cn_zero K p).symm
  | 3, _ => rfl
  | _ + 4, _ => (cn_zero K p).symm

theorem Lg_cn : ∀ g (f : List Nat → R) (p : Bool) s, Lg K g (fun u => cn K p (f u)) s = cn K p (Lg K g f s)
  | 0, _, p, _ => (cn_zero K p).symm
  | _ + 1, _, p, [] => (cn_zero K p).symm
  | g + 1, f, p, d :: t => by
    have ih : Lg K g (fun u => cn K p (f (d :: u))) t = cn K p (Lg K g (fun u => f (d :: u)) t) :=
      Lg_cn g (fun u => f (d :: u)) p t
    show K.add (aL K (fun u => cn K p (f u)) d t) (Lg K g (fun u => cn K p (f (d :: u))) t)
      = cn K p (K.add (aL K f d t) (Lg K g (fun u => f (d :: u)) t))
    rw [aL_cn K f p d t, ih, cn_add]

/-- the Λ-side digit piece. -/
theorem piece1 (f : List Nat → R) (g : Nat) (t : List Nat) (hv : Valid g t) : ∀ d, d < 4 →
    cn K (bx (ep (ph d)) (par (phs t))) (aL K (Fs K f) (ph d) (phs t)) = cn K (pg g) (aΛ K f d t)
  | 0, _ => by
    show cn K (bx false (par (phs t))) (cn K (bx false (par (phs (phs t)))) (f (3 :: phs (phs t))))
      = cn K (pg g) (f (3 :: t))
    rw [phs_phs t, ← cn_bx, B2, par_pair g t hv]
  | 1, _ => by
    show cn K (bx true (par (phs t))) K.zero = cn K (pg g) K.zero
    rw [cn_zero, cn_zero]
  | 2, _ => by
    show cn K (bx false (par (phs t))) K.zero = cn K (pg g) K.zero
    rw [cn_zero, cn_zero]
  | 3, _ => by
    show cn K (bx true (par (phs t))) K.zero = cn K (pg g) K.zero
    rw [cn_zero, cn_zero]
  | n + 4, h => (lt4_absurd n h).elim

/-- **F L F = (−1)^(g − 1) Λ for the signed Fourier map.** -/
theorem fourS_conj : ∀ g (f : List Nat → R) s, Valid g s → Fs K (Lg K g (Fs K f)) s = cn K (sgn g) (Λg K g f s)
  | 0, _, _, _ => by
    show cn K _ K.zero = cn K true K.zero
    rw [cn_zero, cn_zero]
  | _ + 1, _, [], h => False.elim h
  | g + 1, f, d :: t, h => by
    have hv : d < 4 ∧ Valid g t := h
    have ih : cn K (par (phs t)) (Lg K g (Fs K (fun v => f (d :: v))) (phs t))
        = cn K (sgn g) (Λg K g (fun v => f (d :: v)) t) := fourS_conj g (fun v => f (d :: v)) t hv.2
    have hX : Lg K g (Fs K (fun v => f (d :: v))) (phs t)
        = cn K (par (phs t)) (cn K (sgn g) (Λg K g (fun v => f (d :: v)) t)) := by
      rw [← ih, cn_cn]
    have e : Lg K g (fun u => Fs K f (ph d :: u)) (phs t)
        = Lg K g (fun u => cn K (ep d) (Fs K (fun v => f (d :: v)) u)) (phs t) :=
      Lg_ext K g _ _ (fun u => by
        show cn K (bx (ep (ph (ph d))) (par (phs u))) (f (ph (ph d) :: phs u))
          = cn K (ep d) (cn K (par (phs u)) (f (d :: phs u)))
        rw [ph_ph d, cn_bx]) (phs t)
    have hA : Lg K g (fun u => Fs K f (ph d :: u)) (phs t)
        = cn K (ep d) (Lg K g (Fs K (fun v => f (d :: v))) (phs t)) := by
      rw [e]
      exact Lg_cn K g (Fs K (fun v => f (d :: v))) (ep d) (phs t)
    have h2 : cn K (bx (ep (ph d)) (par (phs t))) (cn K (ep d) (cn K (par (phs t))
        (cn K (sgn g) (Λg K g (fun v => f (d :: v)) t)))) = cn K (pg g) (Λg K g (fun v => f (d :: v)) t) := by
      rw [← cn_bx, ← cn_bx, ← cn_bx, B1, epd_pair d hv.1, sgn_succ]
    show cn K (bx (ep (ph d)) (par (phs t)))
        (K.add (aL K (Fs K f) (ph d) (phs t)) (Lg K g (fun u => Fs K f (ph d :: u)) (phs t)))
      = cn K (pg g) (K.add (aΛ K f d t) (Λg K g (fun u => f (d :: u)) t))
    rw [hA, hX, cn_add, cn_add, h2, piece1 K f g t hv.2 d hv.1]

end

end SCBFourSg

#print axioms SCBFourSg.bx
#print axioms SCBFourSg.ep
#print axioms SCBFourSg.ph
#print axioms SCBFourSg.phs
#print axioms SCBFourSg.par
#print axioms SCBFourSg.pg
#print axioms SCBFourSg.sgn
#print axioms SCBFourSg.B1
#print axioms SCBFourSg.B2
#print axioms SCBFourSg.B3
#print axioms SCBFourSg.ph_ph
#print axioms SCBFourSg.phs_phs
#print axioms SCBFourSg.epd_pair
#print axioms SCBFourSg.par_pair
#print axioms SCBFourSg.sgn_succ
#print axioms SCBFourSg.cn
#print axioms SCBFourSg.Fs
#print axioms SCBFourSg.nn
#print axioms SCBFourSg.cn_bx
#print axioms SCBFourSg.cn_cn
#print axioms SCBFourSg.nadd
#print axioms SCBFourSg.nzero
#print axioms SCBFourSg.cn_add
#print axioms SCBFourSg.cn_zero
#print axioms SCBFourSg.aL_cn
#print axioms SCBFourSg.Lg_cn
#print axioms SCBFourSg.piece1
#print axioms SCBFourSg.fourS_conj
