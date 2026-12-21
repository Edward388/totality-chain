/-
  lib/acc/AccMultiLine.lean — T46 shared library, P vs NP cell 4 (A3-EW), PCP soundness algebra (P1): polynomials in
  k variables (MP k: constants for k = 0, lists of coefficients in the first variable for k + 1) over a commutative
  ring, their values (evM), and their restriction to the line t ↦ a + t b (restr, a univariate coefficient list).
  ev_restr: the restriction takes at t the value of the polynomial at the line point lineK k a b t. len_restr: if
  every variable has degree at most d (DegLe), the restriction has at most k d + 1 coefficients. So a low-degree table
  passes every line test (completeness of the line test).
    MP, evH, evM, lineK, mulLin, hornerP, restr, allD, DegLe, ev_mulLin, ev_hornerP, ev_restr, len_mulLin,
    len_hornerP, len_restr
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLineFit

namespace LibAccMultiLine
open DetChain LibRing LibPoly

variable {R : Type} (K : CRing R)

/-- Polynomials in k variables. -/
def MP (R : Type) : Nat → Type
  | 0 => R
  | k + 1 => List (MP R k)

/-- Horner value in the first variable with coefficient values g. -/
def evH {X : Type} (g : X → R) (x0 : R) : List X → R
  | [] => K.zero
  | c :: cs => K.add (g c) (K.mul x0 (evH g x0 cs))

/-- Value at the point x (missing coordinates read as zero). -/
def evM : (k : Nat) → MP R k → List R → R
  | 0, c, _ => c
  | k + 1, cs, x => evH K (fun c => evM k c x.tail) (x.headD K.zero) cs

/-- The line point a + t b in k coordinates. -/
def lineK : Nat → List R → List R → R → List R
  | 0, _, _, _ => []
  | k + 1, a, b, t => K.add (a.headD K.zero) (K.mul t (b.headD K.zero)) :: lineK k a.tail b.tail t

/-- Multiply a univariate polynomial by a0 + b0 t. -/
def mulLin (a0 b0 : R) (h : List R) : List R := addP K (mulC K a0 h) (K.zero :: mulC K b0 h)

def hornerP {X : Type} (f : X → List R) (a0 b0 : R) : List X → List R
  | [] => []
  | c :: cs => addP K (f c) (mulLin K a0 b0 (hornerP f a0 b0 cs))

/-- Restriction to the line a + t b. -/
def restr : (k : Nat) → MP R k → List R → List R → List R
  | 0, c, _, _ => [c]
  | k + 1, cs, a, b => hornerP K (fun c => restr k c a.tail b.tail) (a.headD K.zero) (b.headD K.zero) cs

def allD {X : Type} (P : X → Prop) : List X → Prop
  | [] => True
  | c :: cs => P c ∧ allD P cs

/-- Every variable has degree at most d. -/
def DegLe (d : Nat) : (k : Nat) → MP R k → Prop
  | 0, _ => True
  | k + 1, cs => List.length (α := MP R k) cs ≤ d + 1 ∧ allD (DegLe d k) cs

theorem ev_mulLin (a0 b0 t : R) (h : List R) :
    ev K (mulLin K a0 b0 h) t = K.mul (K.add a0 (K.mul t b0)) (ev K h t) := by
  unfold mulLin
  rw [ev_addP, ev_mulC, ev_cons, ev_mulC]
  lib_ring

theorem ev_hornerP {X : Type} (f : X → List R) (g : X → R) (a0 b0 t : R) (hf : ∀ c, ev K (f c) t = g c) :
    ∀ cs : List X, ev K (hornerP K f a0 b0 cs) t = evH K g (K.add a0 (K.mul t b0)) cs
  | [] => rfl
  | c :: cs => by
    show ev K (addP K (f c) (mulLin K a0 b0 (hornerP K f a0 b0 cs))) t =
      K.add (g c) (K.mul (K.add a0 (K.mul t b0)) (evH K g (K.add a0 (K.mul t b0)) cs))
    rw [ev_addP, ev_mulLin, hf c, ev_hornerP f g a0 b0 t hf cs]

/-- **The restriction takes the polynomial's values on the line.** -/
theorem ev_restr : ∀ (k : Nat) (P : MP R k) (a b : List R) (t : R),
    ev K (restr K k P a b) t = evM K k P (lineK K k a b t)
  | 0, c, _, _, t => by
    show K.add c (K.mul t K.zero) = c
    lib_ring
  | k + 1, cs, a, b, t => by
    show ev K (hornerP K (fun c => restr K k c a.tail b.tail) (a.headD K.zero) (b.headD K.zero) cs) t =
      evH K (fun c => evM K k c (lineK K k a.tail b.tail t)) (K.add (a.headD K.zero) (K.mul t (b.headD K.zero))) cs
    exact ev_hornerP K _ _ _ _ t (fun c => ev_restr k c a.tail b.tail t) cs

theorem len_mulLin (a0 b0 : R) (h : List R) : (mulLin K a0 b0 h).length ≤ h.length + 1 := by
  unfold mulLin
  apply LibInterp.len_addP_le K
  · rw [LibInterp.len_mulC]; exact Nat.le_succ _
  · show (mulC K b0 h).length + 1 ≤ h.length + 1
    rw [LibInterp.len_mulC]; exact Nat.le_refl _

theorem len_hornerP {X : Type} (f : X → List R) (a0 b0 : R) (m : Nat) (hm : 1 ≤ m) (hf : ∀ c, (f c).length ≤ m) :
    ∀ cs : List X, (hornerP K f a0 b0 cs).length + 1 ≤ m + cs.length
  | [] => hm
  | c :: cs => by
    have ih := len_hornerP f a0 b0 m hm hf cs
    show (addP K (f c) (mulLin K a0 b0 (hornerP K f a0 b0 cs))).length + 1 ≤ m + (cs.length + 1)
    apply Nat.succ_le_succ
    apply LibInterp.len_addP_le K
    · exact Nat.le_trans (hf c) (Nat.le_add_right _ _)
    · exact Nat.le_trans (len_mulLin K a0 b0 _) ih

theorem allD_imp {X : Type} (P Q : X → Prop) (h : ∀ c, P c → Q c) : ∀ cs : List X, allD P cs → ∀ c, c ∈ cs → Q c
  | [], _, _, hc => nomatch hc
  | c :: cs, hp, d, hd => by
    cases hd with
    | head => exact h c hp.1
    | tail _ h2 => exact allD_imp P Q h cs hp.2 d h2

theorem len_hornerP_mem {X : Type} (f : X → List R) (a0 b0 : R) (m : Nat) (hm : 1 ≤ m) :
    ∀ cs : List X, (∀ c, c ∈ cs → (f c).length ≤ m) → (hornerP K f a0 b0 cs).length + 1 ≤ m + cs.length
  | [], _ => hm
  | c :: cs, hf => by
    have ih := len_hornerP_mem f a0 b0 m hm cs (fun d hd => hf d (List.Mem.tail _ hd))
    show (addP K (f c) (mulLin K a0 b0 (hornerP K f a0 b0 cs))).length + 1 ≤ m + (cs.length + 1)
    apply Nat.succ_le_succ
    apply LibInterp.len_addP_le K
    · exact Nat.le_trans (hf c (List.Mem.head _)) (Nat.le_add_right _ _)
    · exact Nat.le_trans (len_mulLin K a0 b0 _) ih

/-- **Low degree in every variable: the restriction has at most k d + 1 coefficients.** -/
theorem len_restr (d : Nat) : ∀ (k : Nat) (P : MP R k) (a b : List R), DegLe d k P → (restr K k P a b).length ≤ k * d + 1
  | 0, _, _, _, _ => by show 1 ≤ 0 * d + 1; rw [Nat.zero_mul]; exact Nat.le_refl 1
  | k + 1, cs, a, b, hP => by
    have h := len_hornerP_mem K (fun c => restr K k c a.tail b.tail) (a.headD K.zero) (b.headD K.zero) (k * d + 1)
      (Nat.succ_le_succ (Nat.zero_le _)) cs
      (allD_imp (X := MP R k) _ _ (fun c hc => len_restr d k c a.tail b.tail hc) cs hP.2)
    have h2 : (restr K (k + 1) cs a b).length + 1 ≤ k * d + 1 + (d + 1) :=
      Nat.le_trans h (Nat.add_le_add_left hP.1 _)
    have e : k * d + 1 + (d + 1) = (k + 1) * d + 1 + 1 := by lib_nat
    rw [e] at h2
    exact Nat.le_of_succ_le_succ h2

end LibAccMultiLine

#print axioms LibAccMultiLine.ev_mulLin
#print axioms LibAccMultiLine.ev_hornerP
#print axioms LibAccMultiLine.ev_restr
#print axioms LibAccMultiLine.len_mulLin
#print axioms LibAccMultiLine.len_hornerP
#print axioms LibAccMultiLine.allD_imp
#print axioms LibAccMultiLine.len_hornerP_mem
#print axioms LibAccMultiLine.len_restr
