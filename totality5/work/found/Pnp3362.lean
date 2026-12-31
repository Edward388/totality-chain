/-
  T330 piece 3362. found/Pnp3362 -- H67 route (i), near-linear decider, step (b3b) of the scan plan: one body of the scan.
  Invariant between bodies: the state v is in register S; the registers T, C (clock), Tc (call temporary), U (call
  output) and all call registers d + s are empty; S, T, C, Tc, U are below s. One body for the bit b prepares the call
  (Pnp3360.prep_run, Y = 13 + s), runs the clocked call of a program F with a step bound (Pnp3354.call_comp), and moves
  the answer from U through T back into S. When F computes h on b :: v within the clock m, the body leaves S = h (b :: v),
  restores the invariant, keeps every other register below s, and takes at most
  2 (3 |v| + 1) + 1 + m + callB (|v| + 1) m (maxR F + 17) + 2 (3 |h (b :: v)| + 1) steps (body_run).
    * eB, body_run.
  CIC dependence: none.
-/
import found.Pnp3360
namespace Found.Pnp3362
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins move revApp)
open Found.Pnp21 (Frag Runs runs_seq emit)
open Found.Pnp56 (beq_lt beq_gt)
open Found.Pnp67 (relocP)
open Found.Owf126 (onesC)
open Found.Owf127 (maxR)
open Found.Owf129 (Sub)
open Found.Owf148 (mvR)
open Found.Owf162 (blkF)
open Found.Owf169 (clrA rng)
open Found.Owf170 (e1 callB)
open Found.Pnp3352 (CompRMD)

/-- the address after the call block. -/
def eB (z m s : Nat) (F : List Ins) : Nat := e1 (z + 11 + m) s F + 10 + (maxR F + 17 + 1)

theorem ne_reg (d s a : Nat) (h : a < s) : Nat.beq (d + s) a = false :=
  beq_gt (d + s) a (Nat.lt_of_lt_of_le h (Nat.le_add_left s d))

/-- **one body of the table scan.** -/
theorem body_run (P : List Bool -> Prop) (F : List Ins) (e : PE) (h : List Bool -> List Bool) (hF : CompRMD P F e h)
    (prog : List Ins) (z s S T C Tc U m : Nat) (b : Bool)
    (hSs : S < s) (hTs : T < s) (hCs : C < s) (hTcs : Tc < s) (hUs : U < s)
    (hST : Nat.beq S T = false) (hSC : Nat.beq S C = false) (hSTc : Nat.beq S Tc = false) (hSU : Nat.beq S U = false)
    (hTC : Nat.beq T C = false) (hTTc : Nat.beq T Tc = false) (hTU : Nat.beq T U = false)
    (hCTc : Nat.beq C Tc = false) (hCU : Nat.beq C U = false) (hTcU : Nat.beq Tc U = false)
    (f1 : Frag prog z (move S T)) (f2 : Frag prog (z + 5) (move T (13 + s)))
    (f3 : Found.Pnp20.nthI prog (z + 10) = some (.push (13 + s) b)) (f4 : Frag prog (z + 11) (emit C (onesC m)))
    (hb : Sub prog (z + 11 + m) (blkF (z + 11 + m) C (relocP s F).length (e1 (z + 11 + m) s F + 10) 0 (relocP s F)))
    (hm1 : Frag prog (e1 (z + 11 + m) s F) (move (16 + s) Tc))
    (hm2 : Frag prog (e1 (z + 11 + m) s F + 5) (move Tc U))
    (hc : Sub prog (e1 (z + 11 + m) s F + 10) (clrA (e1 (z + 11 + m) s F + 10) (C :: rng s (maxR F + 17))))
    (f5 : Frag prog (eB z m s F) (move U T)) (f6 : Frag prog (eB z m s F + 5) (move T S))
    (v : List Bool) (hy : P (b :: v)) (hm : pe e (b :: v).length <= m)
    (x : Nat -> List Bool) (xS : x S = v) (xT : x T = []) (xC : x C = []) (xTc : x Tc = []) (xU : x U = [])
    (xs : forall d, x (d + s) = []) :
    Exists fun N => Exists fun R2 =>
      N <= ((3 * v.length + 1) + (3 * v.length + 1) + 1 + m) + callB (b :: v).length m (maxR F + 17) +
        ((3 * (h (b :: v)).length + 1) + (3 * (h (b :: v)).length + 1)) /\
      Runs prog N z x (eB z m s F + 10) R2 /\
      R2 S = h (b :: v) /\ R2 T = [] /\ R2 C = [] /\ R2 Tc = [] /\ R2 U = [] /\ (forall d, R2 (d + s) = []) /\
      (forall i, i < s -> Nat.beq i S = false -> Nat.beq i T = false -> Nat.beq i C = false -> Nat.beq i Tc = false ->
        Nat.beq i U = false -> R2 i = x i) := by
  have hTS := Found.Pnp70.nsym S T hST
  have hUT := Found.Pnp70.nsym T U hTU
  have bSY : Nat.beq S (13 + s) = false := beq_lt S (13 + s) (Nat.lt_of_lt_of_le hSs (Nat.le_add_left s 13))
  have bTY : Nat.beq T (13 + s) = false := beq_lt T (13 + s) (Nat.lt_of_lt_of_le hTs (Nat.le_add_left s 13))
  have bCY : Nat.beq C (13 + s) = false := beq_lt C (13 + s) (Nat.lt_of_lt_of_le hCs (Nat.le_add_left s 13))
  have hCS := Found.Pnp70.nsym S C hSC
  have hCT := Found.Pnp70.nsym T C hTC
  have xY : x (13 + s) = [] := xs 13
  -- preparation
  have ⟨R, rR, RY, RC, RS, RT, Ro⟩ := Found.Pnp3360.prep_run prog z S T (13 + s) C m b f1 f2 f3 f4 hST bTY bSY hCS hCT bCY v x xS xT xY xC
  have RTc : R Tc = [] := (Ro Tc (Found.Pnp70.nsym S Tc hSTc) (Found.Pnp70.nsym T Tc hTTc)
    (beq_lt Tc (13 + s) (Nat.lt_of_lt_of_le hTcs (Nat.le_add_left s 13))) (Found.Pnp70.nsym C Tc hCTc)).trans xTc
  have RU : R U = [] := (Ro U (Found.Pnp70.nsym S U hSU) (Found.Pnp70.nsym T U hTU)
    (beq_lt U (13 + s) (Nat.lt_of_lt_of_le hUs (Nat.le_add_left s 13))) (Found.Pnp70.nsym C U hCU)).trans xU
  have Rin : forall i, R (i + s) = Found.Pnp59.inpR (b :: v) i := by
    refine Found.Pnp3360.inp_ok R s (b :: v) RY ?_
    intro d hd
    have e13 : Nat.beq (d + s) (13 + s) = false := (Found.Pnp56.beq_add_r d 13 s).trans hd
    exact (Ro (d + s) (ne_reg d s S hSs) (ne_reg d s T hTs) e13 (ne_reg d s C hCs)).trans (xs d)
  -- the call
  have ⟨N, R', hN, rC, R'U, R's, R'C, R'o⟩ := Found.Pnp3354.call_comp P F e h hF prog (z + 11 + m) C s Tc U hCs hTcs hUs hCTc hCU hTcU
    hb hm1 hm2 hc m (b :: v) hy hm R Rin RC RTc RU
  -- moving the answer back
  have R'T : R' T = [] := (R'o T hTs hTC hTU).trans RT
  have R'S : R' S = [] := (R'o S hSs hSC hSU).trans RS
  have ⟨R1, r1, R1T, R1U, R1o⟩ := mvR prog (eB z m s F) U T f5 hUT (h (b :: v)) R' R'U R'T
  have R1S : R1 S = [] := (R1o S hSU hST).trans R'S
  have ⟨R2, r2, R2S, R2T, R2o⟩ := mvR prog (eB z m s F + 5) T S f6 hTS (revApp (h (b :: v)) []) R1 R1T R1S
  rw [Found.Owf147.len_revApp_nil] at r2
  refine Exists.intro ((3 * v.length + 1 + (3 * v.length + 1) + 1 + m) + N + ((3 * (h (b :: v)).length + 1) + (3 * (h (b :: v)).length + 1)))
    (Exists.intro R2 (And.intro ?_ (And.intro ?_ ?_)))
  · exact Nat.add_le_add (Nat.add_le_add_left hN _) (Nat.le_refl _)
  · have r01 := runs_seq prog _ _ z (z + 11 + m) (eB z m s F) x R R' rR rC
    have r012 := runs_seq prog _ _ z (eB z m s F) (eB z m s F + 5) x R' R1 r01 r1
    have r0123 := runs_seq prog _ _ z (eB z m s F + 5) (eB z m s F + 5 + 5) x R1 R2 r012 r2
    have e5 : (3 * v.length + 1 + (3 * v.length + 1) + 1 + m + N + (3 * (h (b :: v)).length + 1) + (3 * (h (b :: v)).length + 1))
        = (3 * v.length + 1 + (3 * v.length + 1) + 1 + m + N + ((3 * (h (b :: v)).length + 1) + (3 * (h (b :: v)).length + 1))) :=
      Nat.add_assoc _ _ _
    rw [e5] at r0123
    exact r0123
  · refine And.intro (R2S.trans (Found.Owf125.rev_rev _)) (And.intro R2T ?_)
    have bUS := Found.Pnp70.nsym S U hSU
    have bTcS := Found.Pnp70.nsym S Tc hSTc
    have bTcT := Found.Pnp70.nsym T Tc hTTc
    have bTcU := hTcU
    have bCU := hCU
    refine And.intro ((R2o C hCT hCS).trans ((R1o C hCU hCT).trans R'C)) (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
    · exact (R2o Tc bTcT bTcS).trans ((R1o Tc bTcU bTcT).trans ((R'o Tc hTcs (Found.Pnp70.nsym C Tc hCTc) bTcU).trans RTc))
    · exact (R2o U (Found.Pnp70.nsym T U hTU) bUS).trans R1U
    · intro d
      exact (R2o (d + s) (ne_reg d s T hTs) (ne_reg d s S hSs)).trans ((R1o (d + s) (ne_reg d s U hUs) (ne_reg d s T hTs)).trans (R's d))
    · intro i his hiS hiT hiC hiTc hiU
      have hiY : Nat.beq i (13 + s) = false := beq_lt i (13 + s) (Nat.lt_of_lt_of_le his (Nat.le_add_left s 13))
      exact (R2o i hiT hiS).trans ((R1o i hiU hiT).trans ((R'o i his hiC hiU).trans (Ro i hiS hiT hiY hiC)))

end Found.Pnp3362

#print axioms Found.Pnp3362.ne_reg
#print axioms Found.Pnp3362.body_run
