/-
  lib/Quat11NonPrin.lean — T46 shared library (G2178, for agent1 T51/G4 Brandt matrix B(2), E1b-ii/E1b-v): the left
  ideals I = Λx + 2Λ of Λ = ℤ[θ] ⊕ ℤ[θ]j (θ² = θ − 3, j² = −1) for x = θ + j and x = 1 + θj contain no element of
  norm 2, so (all norm-2 elements being units times 1 + j, lib/Quat11Assoc) they are not Λ(1 + j): together with
  Λ(1 + j) + 2Λ these are the three left ideals of norm 2, one principal and two not (B₁₁(2) = 1, B₁₂(2) = 2).
    qm_add_l, qm_add_r, padd_assoc     bilinearity of the CD product (any CD double)
    ev, oddI, sepB, sep                 parity: t − v has an odd coordinate ⇒ t ≠ v + 2U
    par                                 a = a₀ + 2a₁ with a₀ ∈ {0, 1}
    reduce                              y x + 2z = y₀ x + 2U with y₀ ∈ {0, 1}⁴
    allL, allL_spec                     a Bool "for all" over a list
    no_norm2                            ∀ y z, y x + 2z is never ±1 ± j   (x = θ + j and x = 1 + θj)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Quat11Assoc
import lib.Quat11Enum
import lib.QuatIdeal
import lib.Quat11N3
import lib.LocalTern

namespace LibQuat11NonPrin
open DetChain LibRing LibCDQuat LibQuadT LibQuatIdeal LibQuat11Units LibQuat11N3 LibQuat11Assoc LibQuat11Enum

section CD
variable {R : Type} {K : CRing R} (S : Inv K) (c : R)

theorem qm_add_l (a b x : R × R) : qm S c (padd S a b) x = padd S (qm S c a x) (qm S c b x) := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b; obtain ⟨x1, x2⟩ := x
  show (K.add (K.mul (K.add a1 b1) x1) (K.mul c (K.mul (K.add a2 b2) (S.sg x2))),
        K.add (K.mul (K.add a1 b1) x2) (K.mul (K.add a2 b2) (S.sg x1)))
    = (K.add (K.add (K.mul a1 x1) (K.mul c (K.mul a2 (S.sg x2)))) (K.add (K.mul b1 x1) (K.mul c (K.mul b2 (S.sg x2)))),
       K.add (K.add (K.mul a1 x2) (K.mul a2 (S.sg x1))) (K.add (K.mul b1 x2) (K.mul b2 (S.sg x1))))
  generalize S.sg x1 = s1; generalize S.sg x2 = s2
  exact pair_eq (by lib_ring) (by lib_ring)

theorem qm_add_r (y a b : R × R) : qm S c y (padd S a b) = padd S (qm S c y a) (qm S c y b) := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b; obtain ⟨y1, y2⟩ := y
  show (K.add (K.mul y1 (K.add a1 b1)) (K.mul c (K.mul y2 (S.sg (K.add a2 b2)))),
        K.add (K.mul y1 (K.add a2 b2)) (K.mul y2 (S.sg (K.add a1 b1))))
    = (K.add (K.add (K.mul y1 a1) (K.mul c (K.mul y2 (S.sg a2)))) (K.add (K.mul y1 b1) (K.mul c (K.mul y2 (S.sg b2)))),
       K.add (K.add (K.mul y1 a2) (K.mul y2 (S.sg a1))) (K.add (K.mul y1 b2) (K.mul y2 (S.sg b1))))
  rw [S.add, S.add]
  generalize S.sg a1 = s1; generalize S.sg a2 = s2; generalize S.sg b1 = t1; generalize S.sg b2 = t2
  exact pair_eq (by lib_ring) (by lib_ring)

theorem padd_assoc (a b d : R × R) : padd S (padd S a b) d = padd S a (padd S b d) := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b; obtain ⟨d1, d2⟩ := d
  exact pair_eq (show K.add (K.add a1 b1) d1 = K.add a1 (K.add b1 d1) by lib_ring)
    (show K.add (K.add a2 b2) d2 = K.add a2 (K.add b2 d2) by lib_ring)

end CD

/-! ## parity -/

def ev : Nat → Bool
  | 0 => true
  | n + 1 => !(ev n)

theorem nn : ∀ b : Bool, (!(!b)) = b
  | true => rfl
  | false => rfl

theorem ev_two : ∀ k : Nat, ev (2 * k) = true
  | 0 => rfl
  | k + 1 => by show (!(!(ev (2 * k)))) = true; rw [nn]; exact ev_two k

def oddI (k : Int) : Bool := !(ev k.natAbs)

theorem oddI_two (u : Int) : oddI (2 * u) = false := by
  show (!(ev (2 * u).natAbs)) = false
  rw [abs_two, ev_two]; rfl

def sepB (v t : El) : Bool :=
  oddI (t.1.1 - v.1.1) || oddI (t.1.2 - v.1.2) || oddI (t.2.1 - v.2.1) || oddI (t.2.2 - v.2.2)

def two : El := (((2 : Int), (0 : Int)), ((0 : Int), (0 : Int)))

theorem two_coord (U : El) : qm L11 cc two U
    = (((2 * U.1.1 + -(3 * (0 * U.1.2))), (2 * U.1.2 + 0 * U.1.1 + 1 * (0 * U.1.2))),
       ((2 * U.2.1 + -(3 * (0 * U.2.2))), (2 * U.2.2 + 0 * U.2.1 + 1 * (0 * U.2.2)))) := by
  rw [show two = (((2 : Int), (0 : Int)), O11.zero) from rfl, sc_l]; rfl

/-- **t − v with an odd coordinate ⇒ t ≠ v + 2U.** -/
theorem sep {v t : El} (hs : sepB v t = true) (U : El) : padd L11 v (qm L11 cc two U) ≠ t := by
  intro h
  rw [two_coord] at h
  have h1 : t.1.1 - v.1.1 = 2 * U.1.1 := by
    rw [← h]; show v.1.1 + (2 * U.1.1 + -(3 * (0 * U.1.2))) - v.1.1 = _; lib_int
  have h2 : t.1.2 - v.1.2 = 2 * U.1.2 := by
    rw [← h]; show v.1.2 + (2 * U.1.2 + 0 * U.1.1 + 1 * (0 * U.1.2)) - v.1.2 = _; lib_int
  have h3 : t.2.1 - v.2.1 = 2 * U.2.1 := by
    rw [← h]; show v.2.1 + (2 * U.2.1 + -(3 * (0 * U.2.2))) - v.2.1 = _; lib_int
  have h4 : t.2.2 - v.2.2 = 2 * U.2.2 := by
    rw [← h]; show v.2.2 + (2 * U.2.2 + 0 * U.2.1 + 1 * (0 * U.2.2)) - v.2.2 = _; lib_int
  have : sepB v t = false := by
    unfold sepB; rw [h1, h2, h3, h4, oddI_two, oddI_two, oddI_two, oddI_two]; rfl
  rw [this] at hs; exact Bool.noConfusion hs

/-! ## reduction mod 2 -/

def bits : List Int := [0, 1]

theorem par (a : Int) : ∃ a0 a1 : Int, a0 ∈ bits ∧ a = a0 + 2 * a1 := by
  obtain ⟨k, ρ, hρ, hk⟩ := LibLocalTern.int_rem (m := 2) (by decide) a
  refine ⟨(ρ : Int), k, ?_, by rw [hk]; show (2 : Int) * k + _ = _; lib_int⟩
  cases ρ with
  | zero => exact List.Mem.head _
  | succ r =>
    cases r with
    | zero => exact List.Mem.tail _ (List.Mem.head _)
    | succ r => exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hρ)) (Nat.not_lt_zero r)

def box2 : List El := pairs (pairs bits bits) (pairs bits bits)

theorem split_y (y : El) : ∃ y0 y1 : El, y0 ∈ box2 ∧ y = padd L11 y0 (qm L11 cc two y1) := by
  obtain ⟨⟨a, b⟩, ⟨d, e⟩⟩ := y
  obtain ⟨a0, a1, ha, ea⟩ := par a
  obtain ⟨b0, b1, hb, eb⟩ := par b
  obtain ⟨d0, d1, hd, ed⟩ := par d
  obtain ⟨e0, e1, he, ee⟩ := par e
  refine ⟨((a0, b0), (d0, e0)), ((a1, b1), (d1, e1)), mem_pairs _ (mem_pairs _ ha hb) (mem_pairs _ hd he), ?_⟩
  rw [two_coord]
  show ((a, b), (d, e)) = ((a0 + (2 * a1 + -(3 * (0 * b1))), b0 + (2 * b1 + 0 * a1 + 1 * (0 * b1))),
    (d0 + (2 * d1 + -(3 * (0 * e1))), e0 + (2 * e1 + 0 * d1 + 1 * (0 * e1))))
  rw [ea, eb, ed, ee]
  exact pair_eq (pair_eq (by lib_int) (by lib_int)) (pair_eq (by lib_int) (by lib_int))

theorem two_scal (U V : El) : qm L11 cc (qm L11 cc two U) V = qm L11 cc two (qm L11 cc U V) :=
  qm_assoc L11 cc rfl two U V

/-- **y x + 2z = y₀ x + 2U with y₀ ∈ {0, 1}⁴.** -/
theorem reduce (x y z : El) : ∃ y0 U : El, y0 ∈ box2 ∧
    padd L11 (qm L11 cc y x) (qm L11 cc two z) = padd L11 (qm L11 cc y0 x) (qm L11 cc two U) := by
  obtain ⟨y0, y1, h0, hy⟩ := split_y y
  refine ⟨y0, padd L11 (qm L11 cc y1 x) z, h0, ?_⟩
  rw [hy, qm_add_l, two_scal, padd_assoc, qm_add_r]

/-! ## the check -/

def allL {X : Type} (p : X → Bool) : List X → Bool
  | [] => true
  | x :: l => p x && allL p l

theorem allL_spec {X : Type} (p : X → Bool) {x : X} : ∀ {l : List X}, allL p l = true → x ∈ l → p x = true
  | [], _, h => nomatch h
  | y :: l, h, hm => by
    have hh : (p y && allL p l) = true := h
    cases hm with
    | head => exact LibLocalTern.and_l hh
    | tail _ t => exact allL_spec p (LibLocalTern.and_r hh) t

/-- the four elements of norm 2 -/
def T4 : List El :=
  [(((1 : Int), (0 : Int)), ((1 : Int), (0 : Int))), (((1 : Int), (0 : Int)), ((-1 : Int), (0 : Int))),
   (((-1 : Int), (0 : Int)), ((1 : Int), (0 : Int))), (((-1 : Int), (0 : Int)), ((-1 : Int), (0 : Int)))]

def chk (x : El) : Bool := allL (fun y0 => allL (fun t => sepB (qm L11 cc y0 x) t) T4) box2

theorem no_hit {x : El} (hc : chk x = true) (y z : El) {t : El} (ht : t ∈ T4) :
    padd L11 (qm L11 cc y x) (qm L11 cc two z) ≠ t := by
  obtain ⟨y0, U, h0, e⟩ := reduce x y z
  rw [e]
  exact sep (allL_spec (fun t => sepB (qm L11 cc y0 x) t)
    (allL_spec (fun y0 => allL (fun t => sepB (qm L11 cc y0 x) t) T4) hc h0) ht) U

/-- x₁ = θ + j, x₂ = 1 + θj -/
def x1 : El := (((0 : Int), (1 : Int)), ((1 : Int), (0 : Int)))
def x2 : El := (((1 : Int), (0 : Int)), ((0 : Int), (1 : Int)))

theorem chk1 : chk x1 = true := by decide
theorem chk2 : chk x2 = true := by decide

/-- every norm-2 element lies in T4 -/
theorem norm2_mem {a b d e : Int} (h : en a b + en d e = 2) : ((a, b), (d, e)) ∈ T4 := by
  obtain ⟨b0, e0, ha, hd⟩ := LibQuat11Box.en_two h
  rw [b0, e0]
  cases ha with
  | inl a1 => cases hd with
    | inl d1 => rw [a1, d1]; exact List.Mem.head _
    | inr d1 => rw [a1, d1]; exact List.Mem.tail _ (List.Mem.head _)
  | inr a1 => cases hd with
    | inl d1 => rw [a1, d1]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
    | inr d1 => rw [a1, d1]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))

/-- **Λ(θ + j) + 2Λ contains no element of norm 2.** -/
theorem no_norm2_1 (y z : El) {a b d e : Int} (h : en a b + en d e = 2) :
    padd L11 (qm L11 cc y x1) (qm L11 cc two z) ≠ ((a, b), (d, e)) :=
  no_hit chk1 y z (norm2_mem h)

/-- **Λ(1 + θj) + 2Λ contains no element of norm 2.** -/
theorem no_norm2_2 (y z : El) {a b d e : Int} (h : en a b + en d e = 2) :
    padd L11 (qm L11 cc y x2) (qm L11 cc two z) ≠ ((a, b), (d, e)) :=
  no_hit chk2 y z (norm2_mem h)

end LibQuat11NonPrin

#print axioms LibQuat11NonPrin.qm_add_l
#print axioms LibQuat11NonPrin.qm_add_r
#print axioms LibQuat11NonPrin.sep
#print axioms LibQuat11NonPrin.reduce
#print axioms LibQuat11NonPrin.chk1
#print axioms LibQuat11NonPrin.chk2
#print axioms LibQuat11NonPrin.no_norm2_1
#print axioms LibQuat11NonPrin.no_norm2_2

#print axioms LibQuat11NonPrin.padd_assoc
#print axioms LibQuat11NonPrin.nn
#print axioms LibQuat11NonPrin.ev_two
#print axioms LibQuat11NonPrin.oddI_two
#print axioms LibQuat11NonPrin.two_coord
#print axioms LibQuat11NonPrin.par
#print axioms LibQuat11NonPrin.split_y
#print axioms LibQuat11NonPrin.two_scal
#print axioms LibQuat11NonPrin.allL_spec
#print axioms LibQuat11NonPrin.no_hit
#print axioms LibQuat11NonPrin.norm2_mem
