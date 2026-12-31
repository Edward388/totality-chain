/-
  hodge/StairMono.lean — HODGE goal HC-T1d-2c-8c2c-5b (the coordinates of staircase points as overlaps): for every
  staircase chain over a product of two simplices of the octahedral complex, both projections are monotone, two
  consecutive positions never repeat both projections, and the projections have the same length (checked on all
  pairs of simplices and all patterns, all_ok). With hodge/ChainCoord.coord_ovl and hodge/StairEnc.kp_stair
  this gives the coordinate of the point of a staircase simplex at enc (i, r) as the overlap of the two cumulative
  block intervals of its projections (stair_coord).
    band, monoB, mono_of     a Boolean test for Mono and its soundness
    hdB, hd_of               a Boolean test that consecutive positions differ, and its soundness
    okB, all_ok, ok_of       the test on every staircase chain
    lohi                     the block ends lo = max, hi = min
    stair_coord              the coordinate formula
  Lean 4 core plus hodge/StairEnc, hodge/ChainCoord. Proofs by hand; all_ok by rfl.
-/
import hodge.StairEnc
import hodge.ChainCoord

namespace StairMono
open Open.HodgeF LibRat Open.RQ OvlLip CumLip OvlCum ChainCum ChainCoord

theorem band {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | false => exact Bool.noConfusion h
  | true => exact ⟨rfl, h⟩

/-- A Boolean test for a monotone list. -/
def monoB : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: l => Nat.ble a b && monoB (b :: l)

theorem mono_of : ∀ l : List Nat, monoB l = true → Mono l
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: b :: l, h => ⟨Nat.le_of_ble_eq_true (band h).1, mono_of (b :: l) (band h).2⟩

/-- A Boolean test that two consecutive positions never repeat both entries. -/
def hdB : List Nat → List Nat → Bool
  | [], _ => true
  | [_], _ => true
  | _ :: _ :: _, [] => true
  | _ :: _ :: _, [_] => true
  | a :: b :: l, c :: d :: m => (!(Nat.beq a b && Nat.beq c d)) && hdB (b :: l) (d :: m)

theorem hd_of : ∀ (vs ws : List Nat), hdB vs ws = true → ws.length = vs.length →
    ∀ j, j + 1 < vs.length → ¬ (nthD vs j 0 = nthD vs (j + 1) 0 ∧ nthD ws j 0 = nthD ws (j + 1) 0)
  | [], _, _, _, j, hj => absurd hj (Nat.not_succ_le_zero _)
  | [_], _, _, _, j, hj => absurd (Nat.le_of_succ_le_succ hj) (Nat.not_succ_le_zero j)
  | _ :: _ :: _, [], _, hl, _, _ => Nat.noConfusion hl
  | _ :: _ :: _, [_], _, hl, _, _ => Nat.noConfusion (Nat.succ.inj hl)
  | a :: b :: l, c :: d :: m, h, _, 0, _ => fun p => by
    have e1 : a = b := p.1
    have e2 : c = d := p.2
    have h1 := (band h).1
    rw [e1, e2, beq_self b, beq_self d] at h1
    exact Bool.noConfusion h1
  | _ :: b :: l, _ :: d :: m, h, hl, j + 1, hj =>
    hd_of (b :: l) (d :: m) (band h).2 (Nat.succ.inj hl) j (Nat.lt_of_succ_lt_succ hj)

/-- The test on one staircase chain. -/
def okB (s1 s2 : Simp) (pat : List Bool) : Bool :=
  monoB (StairC.stairL s1 true pat 0) && monoB (StairC.stairL s2 false pat 0)
    && hdB (StairC.stairL s1 true pat 0) (StairC.stairL s2 false pat 0)
    && Nat.beq (StairC.stairL s2 false pat 0).length (StairC.stairL s1 true pat 0).length

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- The test holds on every staircase chain over the octahedral complex. -/
theorem all_ok : P1Oct.octK.all (fun s1 => P1Oct.octK.all (fun s2 =>
    (StairC.pats (StairC.lenP s1) (StairC.lenP s2)).all (okB s1 s2))) = true := rfl

theorem ok_of (s1 s2 : Simp) (h1 : s1 ∈ P1Oct.octK) (h2 : s2 ∈ P1Oct.octK) (pat : List Bool)
    (hp : pat ∈ StairC.pats (StairC.lenP s1) (StairC.lenP s2)) : okB s1 s2 pat = true := by
  have a1 := P1Oct.mem_of_all (fun s1 => P1Oct.octK.all (fun s2 =>
    (StairC.pats (StairC.lenP s1) (StairC.lenP s2)).all (okB s1 s2))) all_ok h1
  have a2 : P1Oct.octK.all (fun s2 => (StairC.pats (StairC.lenP s1) (StairC.lenP s2)).all (okB s1 s2)) = true := a1
  have a3 := P1Oct.mem_of_all (fun s2 => (StairC.pats (StairC.lenP s1) (StairC.lenP s2)).all (okB s1 s2)) a2 h2
  have a4 : (StairC.pats (StairC.lenP s1) (StairC.lenP s2)).all (okB s1 s2) = true := a3
  exact P1Oct.mem_of_all (okB s1 s2) a4 hp

/-- The block ends: lo = max (a, b), hi = min (c, d). -/
theorem lohi (a b c d : Nat) : ∃ lo hi, a ≤ lo ∧ b ≤ lo ∧ (lo = a ∨ lo = b) ∧ hi ≤ c ∧ hi ≤ d ∧ (hi = c ∨ hi = d) :=
  match Nat.lt_or_ge a b, Nat.lt_or_ge c d with
  | .inl hab, .inl hcd => ⟨b, c, Nat.le_of_lt hab, Nat.le_refl b, .inr rfl, Nat.le_refl c, Nat.le_of_lt hcd, .inl rfl⟩
  | .inl hab, .inr hcd => ⟨b, d, Nat.le_of_lt hab, Nat.le_refl b, .inr rfl, hcd, Nat.le_refl d, .inr rfl⟩
  | .inr hab, .inl hcd => ⟨a, c, Nat.le_refl a, hab, .inl rfl, Nat.le_refl c, Nat.le_of_lt hcd, .inl rfl⟩
  | .inr hab, .inr hcd => ⟨a, d, Nat.le_refl a, hab, .inl rfl, hcd, Nat.le_refl d, .inr rfl⟩

/-- **The coordinate of the point of a staircase simplex at enc (i, r) is the overlap of the cumulative block
    intervals of its two projections.** -/
theorem stair_coord (s1 s2 : Simp) (h1 : s1 ∈ P1Oct.octK) (h2 : s2 ∈ P1Oct.octK) (pat : List Bool)
    (hp : pat ∈ StairC.pats (StairC.lenP s1) (StairC.lenP s2)) (t : List Q) (hu : NNW (bary t)) (i r : Nat)
    (hr : r < 6) (hV : ProdOct.enc i r < 36) :
    nthD (kPoint 36 (StairC.stairC s1 s2 pat 0 0) t) (ProdOct.enc i r) zeroQ
      = ovl (cum (bary t) (cntLt (StairC.stairL s1 true pat 0) i)) (cum (bary t) (cntLt (StairC.stairL s1 true pat 0) (i + 1)))
          (cum (bary t) (cntLt (StairC.stairL s2 false pat 0) r)) (cum (bary t) (cntLt (StairC.stairL s2 false pat 0) (r + 1))) := by
  have ok := ok_of s1 s2 h1 h2 pat hp
  have o1 := band ok
  have o2 := band o1.1
  have o3 := band o2.1
  have hl : (StairC.stairL s2 false pat 0).length = (StairC.stairL s1 true pat 0).length := Nat.eq_of_beq_eq_true o1.2
  rw [StairEnc.kp_stair s1 s2 h1 h2 pat hp t i r hr hV]
  match lohi (cntLt (StairC.stairL s1 true pat 0) i) (cntLt (StairC.stairL s2 false pat 0) r)
      (cntLt (StairC.stairL s1 true pat 0) (i + 1)) (cntLt (StairC.stairL s2 false pat 0) (r + 1)) with
  | ⟨lo, hi, l1, l2, l3, u1, u2, u3⟩ =>
    exact coord_ovl _ _ (bary t) hu (mono_of _ o3.1) (mono_of _ o3.2) hl
      (hd_of _ _ o2.2 hl) i r lo hi l1 l2 l3 u1 u2 u3

end StairMono

#print axioms StairMono.band
#print axioms StairMono.monoB
#print axioms StairMono.mono_of
#print axioms StairMono.hdB
#print axioms StairMono.hd_of
#print axioms StairMono.okB
#print axioms StairMono.all_ok
#print axioms StairMono.ok_of
#print axioms StairMono.lohi
#print axioms StairMono.stair_coord
