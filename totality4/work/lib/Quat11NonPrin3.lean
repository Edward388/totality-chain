/-
  lib/Quat11NonPrin3.lean — T46 shared library (G2183, for agent1 T51/G4 Brandt matrix B(3)): the left ideals
  Λx + 3Λ of Λ = ℤ[θ] ⊕ ℤ[θ]j (θ² = θ − 3, j² = −1) for x = θ + θj and x = θ − θj contain no element of norm 3,
  so they are not principal (the norm-3 elements are units times θ or θ − 1, lib/Quat11Orb3).  Of the four left
  ideals of norm 3, two are Λθ and Λ(θ − 1) and two are not principal (B₁₁(3) = 2, B₁₂(3) = 2).
    r3, r3_three, abs_three, nzI        residues mod 3 by hand; |3d| = 3|d|
    sep3                                t − v with a coordinate ≢ 0 (mod 3) ⇒ t ≠ v + 3U
    par3, reduce3                       y x + 3z = y₀ x + 3U with y₀ ∈ {0, 1, 2}⁴
    no_norm3_a, no_norm3_b              ∀ y z, y x + 3z never has norm 3
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Quat11NonPrin
import lib.Quat11Orb3

namespace LibQuat11NonPrin3
open DetChain LibRing LibCDQuat LibQuadT LibQuatIdeal LibQuat11Units LibQuat11Assoc LibQuat11Enum LibQuat11NonPrin
  LibQuat11Orb3

def nx : Nat → Nat
  | 0 => 1
  | 1 => 2
  | _ + 2 => 0

def r3 : Nat → Nat
  | 0 => 0
  | n + 1 => nx (r3 n)

theorem r3_three : ∀ k : Nat, r3 (3 * k) = 0
  | 0 => rfl
  | k + 1 => by show nx (nx (nx (r3 (3 * k)))) = 0; rw [r3_three k]; rfl

theorem abs_three : ∀ d : Int, (3 * d).natAbs = 3 * d.natAbs
  | .ofNat _ => rfl
  | .negSucc _ => rfl

def nzI (k : Int) : Bool := !(Nat.beq (r3 k.natAbs) 0)

theorem nzI_three (u : Int) : nzI (3 * u) = false := by
  show (!(Nat.beq (r3 (3 * u).natAbs) 0)) = false
  rw [abs_three, r3_three]; rfl

def sepB3 (v t : El) : Bool :=
  nzI (t.1.1 - v.1.1) || nzI (t.1.2 - v.1.2) || nzI (t.2.1 - v.2.1) || nzI (t.2.2 - v.2.2)

def three : El := (((3 : Int), (0 : Int)), ((0 : Int), (0 : Int)))

theorem three_coord (U : El) : qm L11 cc three U
    = (((3 * U.1.1 + -(3 * (0 * U.1.2))), (3 * U.1.2 + 0 * U.1.1 + 1 * (0 * U.1.2))),
       ((3 * U.2.1 + -(3 * (0 * U.2.2))), (3 * U.2.2 + 0 * U.2.1 + 1 * (0 * U.2.2)))) := by
  rw [show three = (((3 : Int), (0 : Int)), O11.zero) from rfl, sc_l]; rfl

theorem sep3 {v t : El} (hs : sepB3 v t = true) (U : El) : padd L11 v (qm L11 cc three U) ≠ t := by
  intro h
  rw [three_coord] at h
  have h1 : t.1.1 - v.1.1 = 3 * U.1.1 := by
    rw [← h]; show v.1.1 + (3 * U.1.1 + -(3 * (0 * U.1.2))) - v.1.1 = _; lib_int
  have h2 : t.1.2 - v.1.2 = 3 * U.1.2 := by
    rw [← h]; show v.1.2 + (3 * U.1.2 + 0 * U.1.1 + 1 * (0 * U.1.2)) - v.1.2 = _; lib_int
  have h3 : t.2.1 - v.2.1 = 3 * U.2.1 := by
    rw [← h]; show v.2.1 + (3 * U.2.1 + -(3 * (0 * U.2.2))) - v.2.1 = _; lib_int
  have h4 : t.2.2 - v.2.2 = 3 * U.2.2 := by
    rw [← h]; show v.2.2 + (3 * U.2.2 + 0 * U.2.1 + 1 * (0 * U.2.2)) - v.2.2 = _; lib_int
  have : sepB3 v t = false := by
    unfold sepB3; rw [h1, h2, h3, h4, nzI_three, nzI_three, nzI_three, nzI_three]; rfl
  rw [this] at hs; exact Bool.noConfusion hs

def trits : List Int := [0, 1, 2]

theorem par3 (a : Int) : ∃ a0 a1 : Int, a0 ∈ trits ∧ a = a0 + 3 * a1 := by
  obtain ⟨k, ρ, hρ, hk⟩ := LibLocalTern.int_rem (m := 3) (by decide) a
  refine ⟨(ρ : Int), k, ?_, by rw [hk]; show (3 : Int) * k + _ = _; lib_int⟩
  cases ρ with
  | zero => exact List.Mem.head _
  | succ r =>
    cases r with
    | zero => exact List.Mem.tail _ (List.Mem.head _)
    | succ r =>
      cases r with
      | zero => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
      | succ r =>
        have h0 : r < 0 := Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hρ))
        exact absurd h0 (Nat.not_lt_zero r)

def box3 : List El := pairs (pairs trits trits) (pairs trits trits)

theorem split_y3 (y : El) : ∃ y0 y1 : El, y0 ∈ box3 ∧ y = padd L11 y0 (qm L11 cc three y1) := by
  obtain ⟨⟨a, b⟩, ⟨d, e⟩⟩ := y
  obtain ⟨a0, a1, ha, ea⟩ := par3 a
  obtain ⟨b0, b1, hb, eb⟩ := par3 b
  obtain ⟨d0, d1, hd, ed⟩ := par3 d
  obtain ⟨e0, e1, he, ee⟩ := par3 e
  refine ⟨((a0, b0), (d0, e0)), ((a1, b1), (d1, e1)), mem_pairs _ (mem_pairs _ ha hb) (mem_pairs _ hd he), ?_⟩
  rw [three_coord]
  show ((a, b), (d, e)) = ((a0 + (3 * a1 + -(3 * (0 * b1))), b0 + (3 * b1 + 0 * a1 + 1 * (0 * b1))),
    (d0 + (3 * d1 + -(3 * (0 * e1))), e0 + (3 * e1 + 0 * d1 + 1 * (0 * e1))))
  rw [ea, eb, ed, ee]
  exact pair_eq (pair_eq (by lib_int) (by lib_int)) (pair_eq (by lib_int) (by lib_int))

theorem reduce3 (x y z : El) : ∃ y0 U : El, y0 ∈ box3 ∧
    padd L11 (qm L11 cc y x) (qm L11 cc three z) = padd L11 (qm L11 cc y0 x) (qm L11 cc three U) := by
  obtain ⟨y0, y1, h0, hy⟩ := split_y3 y
  refine ⟨y0, padd L11 (qm L11 cc y1 x) z, h0, ?_⟩
  rw [hy, qm_add_l, qm_assoc L11 cc rfl three y1 x, padd_assoc, qm_add_r]

def chk3 (x : El) : Bool :=
  allL (fun y0 => allL (fun u => allL (fun r => sepB3 (qm L11 cc y0 x) (qm L11 cc u r)) reps) uni) box3

theorem no_hit3 {x : El} (hc : chk3 x = true) (y z : El) {u r : El} (hu : u ∈ uni) (hr : r ∈ reps) :
    padd L11 (qm L11 cc y x) (qm L11 cc three z) ≠ qm L11 cc u r := by
  obtain ⟨y0, U, h0, e⟩ := reduce3 x y z
  rw [e]
  exact sep3 (allL_spec (fun r => sepB3 (qm L11 cc y0 x) (qm L11 cc u r))
    (allL_spec (fun u => allL (fun r => sepB3 (qm L11 cc y0 x) (qm L11 cc u r)) reps)
      (allL_spec (fun y0 => allL (fun u => allL (fun r => sepB3 (qm L11 cc y0 x) (qm L11 cc u r)) reps) uni) hc h0)
      hu) hr) U

/-- x = θ + θj and x = θ − θj -/
def xa : El := (((0 : Int), (1 : Int)), ((0 : Int), (1 : Int)))
def xb : El := (((0 : Int), (1 : Int)), ((0 : Int), (-1 : Int)))

theorem chka : chk3 xa = true := by decide
theorem chkb : chk3 xb = true := by decide

/-- **Λ(θ + θj) + 3Λ contains no element of norm 3.** -/
theorem no_norm3_a (y z : El) {a b d e : Int} (h : en a b + en d e = 3) :
    padd L11 (qm L11 cc y xa) (qm L11 cc three z) ≠ ((a, b), (d, e)) := by
  obtain ⟨u, hu, r, hr, er⟩ := three_assoc h
  rw [er]; exact no_hit3 chka y z hu hr

/-- **Λ(θ − θj) + 3Λ contains no element of norm 3.** -/
theorem no_norm3_b (y z : El) {a b d e : Int} (h : en a b + en d e = 3) :
    padd L11 (qm L11 cc y xb) (qm L11 cc three z) ≠ ((a, b), (d, e)) := by
  obtain ⟨u, hu, r, hr, er⟩ := three_assoc h
  rw [er]; exact no_hit3 chkb y z hu hr

end LibQuat11NonPrin3

#print axioms LibQuat11NonPrin3.r3_three
#print axioms LibQuat11NonPrin3.sep3
#print axioms LibQuat11NonPrin3.reduce3
#print axioms LibQuat11NonPrin3.chka
#print axioms LibQuat11NonPrin3.chkb
#print axioms LibQuat11NonPrin3.no_norm3_a
#print axioms LibQuat11NonPrin3.no_norm3_b

#print axioms LibQuat11NonPrin3.abs_three
#print axioms LibQuat11NonPrin3.nzI_three
#print axioms LibQuat11NonPrin3.three_coord
#print axioms LibQuat11NonPrin3.par3
#print axioms LibQuat11NonPrin3.split_y3
#print axioms LibQuat11NonPrin3.no_hit3
