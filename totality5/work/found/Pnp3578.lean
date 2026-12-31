/-
  T330 piece 3578. found/Pnp3578 -- H67 route (i), step 8f-6b: one scan body with a call that has no clock.
  The body of Pnp3362 prepares the call input b :: v from the state in S, emits a clock of m ones and runs the clocked
  call. Here the clock emit is dropped and the call is the direct relocated call of Pnp3577: the moves S -> T -> 13 + s and
  the push of b (prepD_run), then relocP s F at z + 11, the moves of the answer and the clearing, and the moves U -> T -> S
  at eD z F. When F computes h on b :: v (CompRMD), the body leaves S = h (b :: v), restores the empty work, call and
  temporary registers, keeps every other register below s, and takes at most
  (3 |v| + 1) + (3 |v| + 1) + 1 + callD |b :: v| (pe e |b :: v|) (maxR F + 17) + 2 (3 |h (b :: v)| + 1) steps
  (bodyD_run). The program has no budget constant.
    * eD, prepD_run, bodyD_run.
  CIC dependence: none.
-/
import found.Pnp3577
import found.Pnp3362
namespace Found.Pnp3578
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins upd upd_same upd_other move revApp)
open Found.Pnp21 (Frag Runs runs_seq)
open Found.Pnp56 (beq_lt beq_gt)
open Found.Pnp59 (inpR)
open Found.Pnp67 (relocP)
open Found.Owf127 (maxR)
open Found.Owf129 (Sub)
open Found.Owf148 (mvR)
open Found.Owf169 (clrA rng)
open Found.Pnp3352 (CompRMD)
open Found.Pnp3577 (callD)
open Found.Pnp3362 (ne_reg)

/-- the start of the moves back after a body at z. -/
def eD (z : Nat) (F : List Ins) : Nat := z + 11 + F.length + 10 + (maxR F + 17 + 1)

/-- the preparation with no clock: S -> T -> Y and a push of b. -/
theorem prepD_run (prog : List Ins) (z S T Y : Nat) (b : Bool)
    (h1 : Frag prog z (move S T)) (h2 : Frag prog (z + 5) (move T Y))
    (h3 : Found.Pnp20.nthI prog (z + 10) = some (.push Y b))
    (hST : Nat.beq S T = false) (hTY : Nat.beq T Y = false) (hSY : Nat.beq S Y = false)
    (v : List Bool) (x : Nat -> List Bool) (hS : x S = v) (hT : x T = []) (hY : x Y = []) :
    Exists fun R => Runs prog ((3 * v.length + 1) + (3 * v.length + 1) + 1) z x (z + 11) R /\
      R Y = b :: v /\ R S = [] /\ R T = [] /\
      (forall i, Nat.beq i S = false -> Nat.beq i T = false -> Nat.beq i Y = false -> R i = x i) := by
  have hYT := Found.Pnp70.nsym T Y hTY
  have hYS := Found.Pnp70.nsym S Y hSY
  have ⟨x1, r1, e1T, e1S, e1o⟩ := mvR prog z S T h1 hST v x hS hT
  have h1Y : x1 Y = [] := (e1o Y hYS hYT).trans hY
  have ⟨x2, r2, e2Y, e2T, e2o⟩ := mvR prog (z + 5) T Y h2 hTY (revApp v []) x1 e1T h1Y
  rw [Found.Owf147.len_revApp_nil] at r2
  have r3 := Found.Pnp2869.run1_push prog (z + 10) Y b h3 x2
  refine Exists.intro (upd x2 Y (b :: x2 Y)) (And.intro ?_ ?_)
  · have r12 := runs_seq prog _ _ z (z + 5) (z + 10) x x1 x2 r1 r2
    exact runs_seq prog _ _ z (z + 10) (z + 10 + 1) x x2 _ r12 r3
  · refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
    · rw [upd_same, e2Y, Found.Owf125.rev_rev]
    · rw [upd_other _ Y S _ hSY, e2o S hST hSY, e1S]
    · rw [upd_other _ Y T _ hTY, e2T]
    · intro i hiS hiT hiY
      rw [upd_other _ Y i _ hiY, e2o i hiT hiY, e1o i hiS hiT]

/-- **one body with a call that has no clock.** -/
theorem bodyD_run (P : List Bool -> Prop) (F : List Ins) (e : PE) (h : List Bool -> List Bool) (hF : CompRMD P F e h)
    (prog : List Ins) (z s S T C Tc U : Nat) (b : Bool)
    (hSs : S < s) (hTs : T < s) (hCs : C < s) (hTcs : Tc < s) (hUs : U < s)
    (hST : Nat.beq S T = false) (hSC : Nat.beq S C = false) (hSTc : Nat.beq S Tc = false) (hSU : Nat.beq S U = false)
    (hTC : Nat.beq T C = false) (hTTc : Nat.beq T Tc = false) (hTU : Nat.beq T U = false)
    (hCTc : Nat.beq C Tc = false) (hCU : Nat.beq C U = false) (hTcU : Nat.beq Tc U = false)
    (f1 : Frag prog z (move S T)) (f2 : Frag prog (z + 5) (move T (13 + s)))
    (f3 : Found.Pnp20.nthI prog (z + 10) = some (.push (13 + s) b))
    (hb : Frag prog (z + 11) (relocP s F))
    (hm1 : Frag prog (z + 11 + F.length) (move (16 + s) Tc))
    (hm2 : Frag prog (z + 11 + F.length + 5) (move Tc U))
    (hc : Sub prog (z + 11 + F.length + 10) (clrA (z + 11 + F.length + 10) (C :: rng s (maxR F + 17))))
    (f5 : Frag prog (eD z F) (move U T)) (f6 : Frag prog (eD z F + 5) (move T S))
    (v : List Bool) (hy : P (b :: v))
    (x : Nat -> List Bool) (xS : x S = v) (xT : x T = []) (xC : x C = []) (xTc : x Tc = []) (xU : x U = [])
    (xs : forall d, x (d + s) = []) :
    Exists fun N => Exists fun R2 =>
      N <= ((3 * v.length + 1) + (3 * v.length + 1) + 1) + callD (b :: v).length (pe e (b :: v).length) (maxR F + 17) +
        ((3 * (h (b :: v)).length + 1) + (3 * (h (b :: v)).length + 1)) /\
      Runs prog N z x (eD z F + 10) R2 /\
      R2 S = h (b :: v) /\ R2 T = [] /\ R2 C = [] /\ R2 Tc = [] /\ R2 U = [] /\ (forall d, R2 (d + s) = []) /\
      (forall i, i < s -> Nat.beq i S = false -> Nat.beq i T = false -> Nat.beq i C = false -> Nat.beq i Tc = false ->
        Nat.beq i U = false -> R2 i = x i) := by
  have hTS := Found.Pnp70.nsym S T hST
  have hUT := Found.Pnp70.nsym T U hTU
  have bSY : Nat.beq S (13 + s) = false := beq_lt S (13 + s) (Nat.lt_of_lt_of_le hSs (Nat.le_add_left s 13))
  have bTY : Nat.beq T (13 + s) = false := beq_lt T (13 + s) (Nat.lt_of_lt_of_le hTs (Nat.le_add_left s 13))
  have hCS := Found.Pnp70.nsym S C hSC
  have hCT := Found.Pnp70.nsym T C hTC
  have xY : x (13 + s) = [] := xs 13
  have ⟨R, rR, RY, RS, RT, Ro⟩ := prepD_run prog z S T (13 + s) b f1 f2 f3 hST bTY bSY v x xS xT xY
  have RC : R C = [] := (Ro C hCS hCT (beq_lt C (13 + s) (Nat.lt_of_lt_of_le hCs (Nat.le_add_left s 13)))).trans xC
  have RTc : R Tc = [] := (Ro Tc (Found.Pnp70.nsym S Tc hSTc) (Found.Pnp70.nsym T Tc hTTc)
    (beq_lt Tc (13 + s) (Nat.lt_of_lt_of_le hTcs (Nat.le_add_left s 13)))).trans xTc
  have RU : R U = [] := (Ro U (Found.Pnp70.nsym S U hSU) (Found.Pnp70.nsym T U hTU)
    (beq_lt U (13 + s) (Nat.lt_of_lt_of_le hUs (Nat.le_add_left s 13)))).trans xU
  have Rin : forall i, R (i + s) = inpR (b :: v) i := by
    refine Found.Pnp3360.inp_ok R s (b :: v) RY ?_
    intro d hd
    have e13 : Nat.beq (d + s) (13 + s) = false := (Found.Pnp56.beq_add_r d 13 s).trans hd
    exact (Ro (d + s) (ne_reg d s S hSs) (ne_reg d s T hTs) e13).trans (xs d)
  have ⟨N, R', hN, rC, R'U, R's, R'C, R'o⟩ := Found.Pnp3577.callD_out P F e h hF prog (z + 11) C s Tc U hCs hTcs hUs hCTc hCU hTcU
    hb hm1 hm2 hc (b :: v) hy R Rin RC RTc RU
  have R'T : R' T = [] := (R'o T hTs hTC hTU).trans RT
  have R'S : R' S = [] := (R'o S hSs hSC hSU).trans RS
  have ⟨R1, r1, R1T, R1U, R1o⟩ := mvR prog (eD z F) U T f5 hUT (h (b :: v)) R' R'U R'T
  have R1S : R1 S = [] := (R1o S hSU hST).trans R'S
  have ⟨R2, r2, R2S, R2T, R2o⟩ := mvR prog (eD z F + 5) T S f6 hTS (revApp (h (b :: v)) []) R1 R1T R1S
  rw [Found.Owf147.len_revApp_nil] at r2
  refine Exists.intro ((3 * v.length + 1 + (3 * v.length + 1) + 1) + N + ((3 * (h (b :: v)).length + 1) + (3 * (h (b :: v)).length + 1)))
    (Exists.intro R2 (And.intro ?_ (And.intro ?_ ?_)))
  · exact Nat.add_le_add (Nat.add_le_add_left hN _) (Nat.le_refl _)
  · have r01 := runs_seq prog _ _ z (z + 11) (eD z F) x R R' rR rC
    have r012 := runs_seq prog _ _ z (eD z F) (eD z F + 5) x R' R1 r01 r1
    have r0123 := runs_seq prog _ _ z (eD z F + 5) (eD z F + 5 + 5) x R1 R2 r012 r2
    have e5 : (3 * v.length + 1 + (3 * v.length + 1) + 1 + N + (3 * (h (b :: v)).length + 1) + (3 * (h (b :: v)).length + 1))
        = (3 * v.length + 1 + (3 * v.length + 1) + 1 + N + ((3 * (h (b :: v)).length + 1) + (3 * (h (b :: v)).length + 1))) :=
      Nat.add_assoc _ _ _
    rw [e5] at r0123
    exact r0123
  · refine And.intro (R2S.trans (Found.Owf125.rev_rev _)) (And.intro R2T ?_)
    have bUS := Found.Pnp70.nsym S U hSU
    have bTcS := Found.Pnp70.nsym S Tc hSTc
    have bTcT := Found.Pnp70.nsym T Tc hTTc
    refine And.intro ((R2o C hCT hCS).trans ((R1o C hCU hCT).trans R'C)) (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
    · exact (R2o Tc bTcT bTcS).trans ((R1o Tc hTcU bTcT).trans ((R'o Tc hTcs (Found.Pnp70.nsym C Tc hCTc) hTcU).trans RTc))
    · exact (R2o U (Found.Pnp70.nsym T U hTU) bUS).trans R1U
    · intro d
      exact (R2o (d + s) (ne_reg d s T hTs) (ne_reg d s S hSs)).trans ((R1o (d + s) (ne_reg d s U hUs) (ne_reg d s T hTs)).trans (R's d))
    · intro i his hiS hiT hiC _ hiU
      have hiY : Nat.beq i (13 + s) = false := beq_lt i (13 + s) (Nat.lt_of_lt_of_le his (Nat.le_add_left s 13))
      exact (R2o i hiT hiS).trans ((R1o i hiU hiT).trans ((R'o i his hiC hiU).trans (Ro i hiS hiT hiY)))

end Found.Pnp3578

#print axioms Found.Pnp3578.prepD_run
#print axioms Found.Pnp3578.bodyD_run
