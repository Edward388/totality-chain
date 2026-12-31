/-
  lib/Quat11ThetaP.lean — T46 shared library (G2202, for agent1 T51/G4 theta series of every ideal class): a sound
  and complete decided membership test for the left ideals Λg + pΛ of Λ = ℤ[θ] ⊕ ℤ[θ]j (θ² = θ − 3, j² = −1),
  any p = q + 1, and the resulting theta coefficients #{x ∈ Λg + pΛ : N(x) = n}.
    dvdP                |d| % p = 0 ⇒ d = p k
    inPB, inP_sound, inP_complete      the test (anyL over the residue box, all coordinate differences ≡ 0)
    rI, rI_complete, rI_sound          the elements of Λg + pΛ of norm n in the box
    ex_J2               the class J = Λ(θ + j) + 2Λ again: 12 elements of norm 4 (agrees with Quat11ThetaJ)
    ex_P5               a non-principal norm-5 class Λh + 5Λ (lib/Quat11IdealsP5): 0 elements of norm 5
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Quat11ThetaJ
import lib.Quat11IdealsP5

namespace LibQuat11ThetaP
open DetChain LibCDQuat LibQuadT LibQuatIdeal LibQuat11Units LibQuat11Assoc LibQuat11Enum LibQuat11NonPrin
  LibQuat11Ideals2 LibQuat11ModP LibQuat11ThetaJ

variable (q : Nat)

theorem dvdP {d : Int} (h : Nat.beq (d.natAbs % (q + 1)) 0 = true) : ∃ k : Int, d = ((q + 1 : Nat) : Int) * k := by
  have h0 : d.natAbs % (q + 1) = 0 := Nat.eq_of_beq_eq_true h
  rw [LibNatMod.mod_eq_md (Nat.succ_pos q)] at h0
  obtain ⟨c, hc⟩ := LibMod.dvd_of_md_zero h0
  cases LibQuat11Enum.abs_eq hc with
  | inl e => exact ⟨(c : Int), by rw [e]; rfl⟩
  | inr e => exact ⟨-(c : Int), by rw [e, show (((q + 1) * c : Nat) : Int) = ((q + 1 : Nat) : Int) * (c : Int) from rfl]; lib_int⟩

def zD (v t : El) : Bool :=
  Nat.beq ((t.1.1 - v.1.1).natAbs % (q + 1)) 0 && Nat.beq ((t.1.2 - v.1.2).natAbs % (q + 1)) 0 &&
  Nat.beq ((t.2.1 - v.2.1).natAbs % (q + 1)) 0 && Nat.beq ((t.2.2 - v.2.2).natAbs % (q + 1)) 0

def inPB (g t : El) : Bool := anyL (fun y0 => zD q (qm L11 cc y0 g) t) (boxP q)

theorem inP_sound {g t : El} (h : inPB q g t = true) : MemP q g t := by
  obtain ⟨y0, _, hy⟩ := anyL_spec _ h
  obtain ⟨e1, e2, e3, e4⟩ := and4 hy
  obtain ⟨k1, h1⟩ := dvdP q e1
  obtain ⟨k2, h2⟩ := dvdP q e2
  obtain ⟨k3, h3⟩ := dvdP q e3
  obtain ⟨k4, h4⟩ := dvdP q e4
  refine ⟨y0, ((k1, k2), (k3, k4)), ?_⟩
  rw [sc_coord]
  generalize qm L11 cc y0 g = v at h1 h2 h3 h4
  obtain ⟨⟨t1, t2⟩, ⟨t3, t4⟩⟩ := t
  obtain ⟨⟨v1, v2⟩, ⟨v3, v4⟩⟩ := v
  show ((t1, t2), (t3, t4)) = ((v1 + (((q + 1 : Nat) : Int) * k1 + -(3 * (0 * k2))), v2 + (((q + 1 : Nat) : Int) * k2 + 0 * k1 + 1 * (0 * k2))),
    (v3 + (((q + 1 : Nat) : Int) * k3 + -(3 * (0 * k4))), v4 + (((q + 1 : Nat) : Int) * k4 + 0 * k3 + 1 * (0 * k4))))
  change t1 - v1 = _ at h1; change t2 - v2 = _ at h2; change t3 - v3 = _ at h3; change t4 - v4 = _ at h4
  exact pair_eq (pair_eq (by rw [← h1]; lib_int) (by rw [← h2]; lib_int)) (pair_eq (by rw [← h3]; lib_int) (by rw [← h4]; lib_int))

theorem zero_mod (u : Int) : Nat.beq ((((q + 1 : Nat) : Int) * u).natAbs % (q + 1)) 0 = true := by
  rw [abs_mul_nat, LibNatMod.mod_eq_md (Nat.succ_pos q), LibMod.md_zero_of_dvd (Nat.succ_pos q) ⟨u.natAbs, rfl⟩]; rfl

theorem inP_complete {g t : El} (h : MemP q g t) : inPB q g t = true := by
  obtain ⟨y, z, hw⟩ := h
  obtain ⟨y0, U, h0, e⟩ := reduceM q g y z
  rw [e, sc_coord] at hw
  refine anyL_of _ h0 ?_
  generalize qm L11 cc y0 g = v at hw
  obtain ⟨⟨t1, t2⟩, ⟨t3, t4⟩⟩ := t
  obtain ⟨⟨v1, v2⟩, ⟨v3, v4⟩⟩ := v
  have q1 : t1 - v1 = ((q + 1 : Nat) : Int) * U.1.1 := by
    have c : t1 = v1 + (((q + 1 : Nat) : Int) * U.1.1 + -(3 * (0 * U.1.2))) := congrArg (fun p : El => p.1.1) hw
    rw [c]; lib_int
  have q2 : t2 - v2 = ((q + 1 : Nat) : Int) * U.1.2 := by
    have c : t2 = v2 + (((q + 1 : Nat) : Int) * U.1.2 + 0 * U.1.1 + 1 * (0 * U.1.2)) := congrArg (fun p : El => p.1.2) hw
    rw [c]; lib_int
  have q3 : t3 - v3 = ((q + 1 : Nat) : Int) * U.2.1 := by
    have c : t3 = v3 + (((q + 1 : Nat) : Int) * U.2.1 + -(3 * (0 * U.2.2))) := congrArg (fun p : El => p.2.1) hw
    rw [c]; lib_int
  have q4 : t4 - v4 = ((q + 1 : Nat) : Int) * U.2.2 := by
    have c : t4 = v4 + (((q + 1 : Nat) : Int) * U.2.2 + 0 * U.2.1 + 1 * (0 * U.2.2)) := congrArg (fun p : El => p.2.2) hw
    rw [c]; lib_int
  show (Nat.beq ((t1 - v1).natAbs % (q + 1)) 0 && Nat.beq ((t2 - v2).natAbs % (q + 1)) 0 &&
    Nat.beq ((t3 - v3).natAbs % (q + 1)) 0 && Nat.beq ((t4 - v4).natAbs % (q + 1)) 0) = true
  rw [q1, q2, q3, q4, zero_mod, zero_mod, zero_mod, zero_mod]; rfl

def rI (g : El) (n : Int) (K : Nat) : List El := flt (inPB q g) (normL n K)

theorem rI_complete {g : El} {a b d e : Int} {n K : Nat} (hm : MemP q g ((a, b), (d, e)))
    (h : en a b + en d e = Int.ofNat n) (hK : 12 * n < 11 * ((K + 1) * (K + 1))) :
    ((a, b), (d, e)) ∈ rI q g (Int.ofNat n) K :=
  mem_flt _ (complete h hK) (inP_complete q hm)

theorem rI_sound {g t : El} {n : Int} {K : Nat} (h : t ∈ rI q g n K) :
    MemP q g t ∧ en t.1.1 t.1.2 + en t.2.1 t.2.2 = n :=
  ⟨inP_sound q (flt_sound _ h), sound (K := K) (rJ_sound.sub _ h)⟩

theorem ex_J2 : (rI 1 g1 4 2).length = 12 := by decide +kernel
theorem ex_P5 : (rI 4 LibQuat11IdealsP5.h0 5 2).length = 0 := by decide +kernel

end LibQuat11ThetaP

#print axioms LibQuat11ThetaP.dvdP
#print axioms LibQuat11ThetaP.inP_sound
#print axioms LibQuat11ThetaP.inP_complete
#print axioms LibQuat11ThetaP.rI_complete
#print axioms LibQuat11ThetaP.rI_sound
#print axioms LibQuat11ThetaP.ex_J2
#print axioms LibQuat11ThetaP.ex_P5

#print axioms LibQuat11ThetaP.zero_mod
