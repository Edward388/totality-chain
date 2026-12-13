/-
  T330 piece 1354. found/Pnp1354 -- the claim check (route (a)-2, step (viii), PNP_MAP note 91
  progress 49: a readout record names a source node w', and the claim table entry C (j + 1) r e is a
  flag bit followed by a node number u of the same width; the record passes when the flag is set and
  u = w', or when the flag is clear, u is all zeros and w' is node 0, the all-zero node standing for
  "no earlier toucher"). allF is the all-zero test and clmB the pure claim check. ClmAt q o c w Y Nn is
  seven instructions: pop the flag of c; on a set flag compare the rest of c with w (EqBAt, Pnp1353);
  on a clear flag require the rest of c and then w to be all zeros. clm_run: it ends at Y when clmB
  holds and at Nn otherwise, within 2 |c| + |w| + 3 steps, with c and w empty when it accepts and
  every other register kept.

  allF, clmB, ClmAt; zero_run, clmB_true, clmB_none, clm_run.
    * allF, clmB, ClmAt; zero_run, clmB_true, clmB_none, clm_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1353

namespace Found.Pnp1354

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_pop_nil irun1_pop_cons)
open Found.Pnp1289 (hcd')
open Found.Pnp70 (bsel)
open Found.Pnp1353 (eqB eqB_refl EqBAt eqb_run)

/-- Every bit is false. -/
def allF : List Bool -> Bool
  | [] => true
  | false :: l => allF l
  | true :: _ => false

/-- The claim check: a flag bit and a node number against the named source node. -/
def clmB : List Bool -> List Bool -> Bool
  | [], _ => false
  | true :: u, w => eqB u w
  | false :: u, w => allF u && allF w

/-- A set flag with the true node passes. -/
theorem clmB_true (u : List Bool) : clmB (true :: u) u = true := eqB_refl u

/-- A clear flag with zero entries passes. -/
theorem clmB_none (u w : List Bool) (hu : allF u = true) (hw : allF w = true) :
    clmB (false :: u) w = true := by
  show (allF u && allF w) = true
  rw [hu, hw]; rfl

/-- Draining a register while its bits are false. -/
theorem zero_run (xs : List (List Bool)) (q : List IIns) (p a E Nn : Nat)
    (h : inthI q p = some (.base (.pop a E p Nn))) :
    forall (l : List Bool) (x : Nat -> List Bool), x a = l ->
      Exists fun N => Exists fun y => N <= l.length + 1 /\ IRuns xs q N p x (bsel (allF l) E Nn) y /\
        (allF l = true -> y a = []) /\ forall i, Nat.beq i a = false -> y i = x i
  | [], x, ha => ⟨1, x, Nat.le_refl 1, irun1_pop_nil xs q p a E p Nn h x ha, fun _ => ha, fun _ _ => rfl⟩
  | true :: l, x, ha => ⟨1, upd x a l, Nat.le_add_left 1 _, irun1_pop_cons xs q p a E p Nn h x true l ha,
      (fun h' => nomatch h'), fun i hi => upd_other x a i l hi⟩
  | false :: l, x, ha => by
    have s0 := irun1_pop_cons xs q p a E p Nn h x false l ha
    obtain ⟨N, y, bN, R, ok, yk⟩ := zero_run xs q p a E Nn h l (upd x a l) (upd_same x a l)
    exact ⟨1 + N, y, Nat.le_trans (Nat.add_le_add_left bN 1) (Nat.le_of_eq (Nat.add_comm 1 _)),
      iruns_seq xs q 1 N _ _ _ _ _ _ s0 R, ok, fun i hi => by rw [yk i hi]; exact upd_other x a i l hi⟩

theorem b1 (a l N : Nat) (h : N <= 2 * a + 2) : 1 + N <= 2 * (a + 1) + l + 3 := by
  have e : 2 * (a + 1) + l + 3 = (1 + (2 * a + 2)) + (l + 2) := by lib_nat
  rw [e]; exact Nat.le_trans (Nat.add_le_add_left h 1) (Nat.le_add_right _ _)

theorem b2 (a l N : Nat) (h : N <= a + 1) : 1 + N <= 2 * (a + 1) + l + 3 := by
  have e : 2 * (a + 1) + l + 3 = (1 + (a + 1)) + (a + l + 3) := by lib_nat
  rw [e]; exact Nat.le_trans (Nat.add_le_add_left h 1) (Nat.le_add_right _ _)

theorem b3 (a l N M : Nat) (h1 : N <= a + 1) (h2 : M <= l + 1) : 1 + (N + M) <= 2 * (a + 1) + l + 3 := by
  have e : 2 * (a + 1) + l + 3 = (1 + ((a + 1) + (l + 1))) + (a + 2) := by lib_nat
  rw [e]; exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add h1 h2) 1) (Nat.le_add_right _ _)

structure ClmAt (q : List IIns) (o c w Y Nn : Nat) : Prop where
  i0 : inthI q o = some (.base (.pop c Nn (o + 1) (o + 3)))
  i1 : inthI q (o + 1) = some (.base (.pop c (o + 2) (o + 1) Nn))
  i2 : inthI q (o + 2) = some (.base (.pop w Y (o + 2) Nn))
  eq : EqBAt q (o + 3) c w Y Nn

/-- Checking a claim entry against the named source node. -/
theorem clm_run (xs : List (List Bool)) (q : List IIns) (o c w Y Nn : Nat) (hc : ClmAt q o c w Y Nn)
    (hcw : Nat.beq c w = false) (lc lw : List Bool) (x : Nat -> List Bool) (hxc : x c = lc) (hxw : x w = lw) :
    Exists fun N => Exists fun y => N <= 2 * lc.length + lw.length + 3 /\
      IRuns xs q N o x (bsel (clmB lc lw) Y Nn) y /\
      (clmB lc lw = true -> y c = [] /\ y w = []) /\
      forall i, Nat.beq i c = false -> Nat.beq i w = false -> y i = x i := by
  have hwc : Nat.beq w c = false := hcd' w c hcw
  cases lc with
  | nil =>
    exact ⟨1, x, Nat.succ_le_succ (Nat.zero_le _), irun1_pop_nil xs q o c Nn (o + 1) (o + 3) hc.i0 x hxc,
      (fun h => nomatch h), fun _ _ _ => rfl⟩
  | cons b u =>
    let x1 := upd x c u
    have x1w : x1 w = lw := by show upd x c u w = lw; rw [upd_other x c w u hwc]; exact hxw
    have x1c : x1 c = u := upd_same x c u
    have k1 : forall i, Nat.beq i c = false -> x1 i = x i := fun i hi => upd_other x c i u hi
    have s0 := irun1_pop_cons xs q o c Nn (o + 1) (o + 3) hc.i0 x b u hxc
    cases b with
    | true =>
      obtain ⟨N, y, bN, R, ok, yk⟩ := eqb_run xs q (o + 3) c w Y Nn hc.eq hcw u lw x1 x1c x1w
      exact ⟨1 + N, y, b1 u.length lw.length N bN, iruns_seq xs q 1 N _ _ _ _ _ _ s0 R, ok,
        fun i h1 h2 => by rw [yk i h1 h2]; exact k1 i h1⟩
    | false =>
      obtain ⟨N1, y1, bN1, R1, ok1, yk1⟩ := zero_run xs q (o + 1) c (o + 2) Nn hc.i1 u x1 x1c
      cases hu : allF u with
      | false =>
        rw [hu] at R1
        have e1 : clmB (false :: u) lw = false := by
          show (allF u && allF lw) = false
          rw [hu]; rfl
        rw [e1]
        exact ⟨1 + N1, y1, b2 u.length lw.length N1 bN1, iruns_seq xs q 1 N1 _ _ _ _ _ _ s0 R1,
          (fun h => nomatch h), fun i h1 _ => by rw [yk1 i h1]; exact k1 i h1⟩
      | true =>
        rw [hu] at R1
        have y1c : y1 c = [] := ok1 hu
        have y1w : y1 w = lw := by rw [yk1 w hwc]; exact x1w
        obtain ⟨N2, y2, bN2, R2, ok2, yk2⟩ := zero_run xs q (o + 2) w Y Nn hc.i2 lw y1 y1w
        have e1 : clmB (false :: u) lw = allF lw := by
          show (allF u && allF lw) = allF lw
          rw [hu]; rfl
        rw [e1]
        exact ⟨1 + (N1 + N2), y2, b3 u.length lw.length N1 N2 bN1 bN2,
          iruns_seq xs q 1 (N1 + N2) _ _ _ _ _ _ s0 (iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2),
          (fun h => ⟨by rw [yk2 c hcw]; exact y1c, ok2 h⟩),
          fun i h1 h2 => by rw [yk2 i h2, yk1 i h1]; exact k1 i h1⟩

end Found.Pnp1354

#print axioms Found.Pnp1354.zero_run
#print axioms Found.Pnp1354.clmB_true
#print axioms Found.Pnp1354.clmB_none
#print axioms Found.Pnp1354.b1
#print axioms Found.Pnp1354.b2
#print axioms Found.Pnp1354.b3
#print axioms Found.Pnp1354.clm_run
