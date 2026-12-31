/-
  T330 piece 3579. found/Pnp3579 -- H67 route (i), step 8f-6c: one round of the table scan with calls that have no clock.
  BodyD prog z s S T C Tc U F b collects the fragments of the body of Pnp3578 for the bit b at z (no clock emit, the
  relocated program at z + 11). With the bodies for bit 0 at z0 and bit 1 at z1, both jumping back to a pop of the table
  register Tb at o, and GoodF of Pnp3366 (every state along the fold is in the domain, has length at most L, and
  pe e (|v| + 1) <= m), the scan from v0 and table l0 exits at ex with S = foldS h v0 l0, the work, call and table
  registers empty, every other low register unchanged, within (bodyBD L m L (maxR F + 17) + 2) |l0| + 1 steps
  (roundD_run). Here m is only a bound in the proof: the program does not contain it.
    * BodyD, bodyBD, callD_mono, bodyD_le, roundD_run.
  CIC dependence: none.
-/
import found.Pnp3578
import found.Pnp3366
namespace Found.Pnp3579
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins move upd upd_same upd_other)
open Found.Pnp21 (Frag Runs)
open Found.Pnp67 (relocP)
open Found.Owf127 (maxR)
open Found.Owf129 (Sub)
open Found.Owf169 (clrA rng)
open Found.Pnp3352 (CompRMD)
open Found.Pnp3366 (foldS GoodF t3_mono)
open Found.Pnp3577 (callD)
open Found.Pnp3578 (eD)

/-- the fragments of one body with no clock for the bit b at z. -/
def BodyD (prog : List Ins) (z s S T C Tc U : Nat) (F : List Ins) (b : Bool) : Prop :=
  Frag prog z (move S T) /\ Frag prog (z + 5) (move T (13 + s)) /\
  Found.Pnp20.nthI prog (z + 10) = some (.push (13 + s) b) /\ Frag prog (z + 11) (relocP s F) /\
  Frag prog (z + 11 + F.length) (move (16 + s) Tc) /\ Frag prog (z + 11 + F.length + 5) (move Tc U) /\
  Sub prog (z + 11 + F.length + 10) (clrA (z + 11 + F.length + 10) (C :: rng s (maxR F + 17))) /\
  Frag prog (eD z F) (move U T) /\ Frag prog (eD z F + 5) (move T S)

/-- the body bound at state length L. -/
def bodyBD (L m H K : Nat) : Nat :=
  ((3 * L + 1) + (3 * L + 1) + 1) + callD (L + 1) m K + ((3 * H + 1) + (3 * H + 1))

theorem callD_mono (Y Y' m m' K : Nat) (hY : Y <= Y') (hm : m <= m') : callD Y m K <= callD Y' m' K := by
  have a : Y + m <= Y' + m' := Nat.add_le_add hY hm
  have t : 3 * (Y + m) + 1 <= 3 * (Y' + m') + 1 := Nat.succ_le_succ (Nat.mul_le_mul_left 3 a)
  exact Nat.add_le_add (Nat.add_le_add hm (Nat.add_le_add t t)) (Nat.mul_le_mul_right (K + 1) (Nat.succ_le_succ a))

theorem bodyD_le (a c L m q K : Nat) (ha : a <= L) (hc : c <= L) (hq : q <= m) :
    ((3 * a + 1) + (3 * a + 1) + 1) + callD (a + 1) q K + ((3 * c + 1) + (3 * c + 1)) <= bodyBD L m L K :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (t3_mono a L ha) 1)
    (callD_mono (a + 1) (L + 1) q m K (Nat.succ_le_succ ha) hq)) (t3_mono c L hc)

/-- **one round of the table scan with no clock.** -/
theorem roundD_run (P : List Bool -> Prop) (F : List Ins) (e : PE) (h : List Bool -> List Bool) (hF : CompRMD P F e h)
    (prog : List Ins) (z0 z1 o ex s S T C Tc U Tb m L : Nat)
    (hSs : S < s) (hTs : T < s) (hCs : C < s) (hTcs : Tc < s) (hUs : U < s) (hTbs : Tb < s)
    (hST : Nat.beq S T = false) (hSC : Nat.beq S C = false) (hSTc : Nat.beq S Tc = false) (hSU : Nat.beq S U = false)
    (hTC : Nat.beq T C = false) (hTTc : Nat.beq T Tc = false) (hTU : Nat.beq T U = false)
    (hCTc : Nat.beq C Tc = false) (hCU : Nat.beq C U = false) (hTcU : Nat.beq Tc U = false)
    (bTbS : Nat.beq Tb S = false) (bTbT : Nat.beq Tb T = false) (bTbC : Nat.beq Tb C = false)
    (bTbTc : Nat.beq Tb Tc = false) (bTbU : Nat.beq Tb U = false)
    (B0 : BodyD prog z0 s S T C Tc U F false) (B1 : BodyD prog z1 s S T C Tc U F true)
    (hpop : Found.Pnp20.nthI prog o = some (.pop Tb ex z0 z1))
    (hj0 : Found.Pnp20.nthI prog (eD z0 F + 10) = some (.jmp o))
    (hj1 : Found.Pnp20.nthI prog (eD z1 F + 10) = some (.jmp o))
    (v0 l0 : List Bool) (hG : GoodF P e h m L v0 l0) (x : Nat -> List Bool)
    (xS : x S = v0) (xTb : x Tb = l0) (xT : x T = []) (xC : x C = []) (xTc : x Tc = []) (xU : x U = [])
    (xs : forall d, x (d + s) = []) :
    Exists fun n => Exists fun y =>
      n <= (bodyBD L m L (maxR F + 17) + 2) * l0.length + 1 /\ Runs prog n o x ex y /\
      y S = foldS h v0 l0 /\ y Tb = [] /\ y T = [] /\ y C = [] /\ y Tc = [] /\ y U = [] /\ (forall d, y (d + s) = []) /\
      (forall i, i < s -> Nat.beq i S = false -> Nat.beq i T = false -> Nat.beq i C = false -> Nat.beq i Tc = false ->
        Nat.beq i U = false -> Nat.beq i Tb = false -> y i = x i) := by
  have bSTb := Found.Pnp70.nsym Tb S bTbS
  have bTTb := Found.Pnp70.nsym Tb T bTbT
  have bCTb := Found.Pnp70.nsym Tb C bTbC
  have bTcTb := Found.Pnp70.nsym Tb Tc bTbTc
  have bUTb := Found.Pnp70.nsym Tb U bTbU
  have key := Found.Pnp3364.loopG_run Tb
    (fun l y => Exists fun v => y S = v /\ foldS h v l = foldS h v0 l0 /\ GoodF P e h m L v l /\ y Tb = l /\
      y T = [] /\ y C = [] /\ y Tc = [] /\ y U = [] /\ (forall d, y (d + s) = []) /\
      (forall i, i < s -> Nat.beq i S = false -> Nat.beq i T = false -> Nat.beq i C = false -> Nat.beq i Tc = false ->
        Nat.beq i U = false -> Nat.beq i Tb = false -> y i = x i))
    prog o z0 z1 (eD z0 F + 10) (eD z1 F + 10) ex (bodyBD L m L (maxR F + 17)) hpop hj0 hj1
    (by
      intro b l y hI hy
      have ⟨v, yS, hf, hg, _, yT, yC, yTc, yU, ys, yo⟩ := hI
      have ⟨hP, hm, hvL, hhL, hg'⟩ := hg
      have hBb : BodyD prog (cond b z1 z0) s S T C Tc U F b := by
        cases b with
        | false => exact B0
        | true => exact B1
      have ⟨f1, f2, f3, hb, hm1, hm2, hc, f5, f6⟩ := hBb
      have ⟨N, R2, hN, rr, R2S, R2T, R2C, R2Tc, R2U, R2s, R2o⟩ := Found.Pnp3578.bodyD_run P F e h hF prog (cond b z1 z0)
        s S T C Tc U b hSs hTs hCs hTcs hUs hST hSC hSTc hSU hTC hTTc hTU hCTc hCU hTcU f1 f2 f3 hb hm1 hm2 hc f5 f6
        v hP (upd y Tb l) ((upd_other y Tb S l bSTb).trans yS) ((upd_other y Tb T l bTTb).trans yT)
        ((upd_other y Tb C l bCTb).trans yC) ((upd_other y Tb Tc l bTcTb).trans yTc) ((upd_other y Tb U l bUTb).trans yU)
        (fun d => (upd_other y Tb (d + s) l (Found.Pnp3362.ne_reg d s Tb hTbs)).trans (ys d))
      have he : eD (cond b z1 z0) F + 10 = cond b (eD z1 F + 10) (eD z0 F + 10) := by
        cases b with
        | false => rfl
        | true => rfl
      have R2Tb : R2 Tb = l := (R2o Tb hTbs bTbS bTbT bTbC bTbTc bTbU).trans (upd_same y Tb l)
      refine Exists.intro N (Exists.intro R2 (And.intro (Nat.le_trans hN (bodyD_le _ _ L m _ _ hvL hhL hm))
        (And.intro (he ▸ rr) (And.intro ?_ R2Tb))))
      refine Exists.intro (h (b :: v)) (And.intro R2S (And.intro hf (And.intro hg' (And.intro R2Tb
        (And.intro R2T (And.intro R2C (And.intro R2Tc (And.intro R2U (And.intro R2s ?_)))))))))
      intro i his hiS hiT hiC hiTc hiU hiTb
      exact (R2o i his hiS hiT hiC hiTc hiU).trans ((upd_other y Tb i l hiTb).trans (yo i his hiS hiT hiC hiTc hiU hiTb)))
    l0 x (Exists.intro v0 (And.intro xS (And.intro rfl (And.intro hG (And.intro xTb (And.intro xT (And.intro xC
      (And.intro xTc (And.intro xU (And.intro xs (fun _ _ _ _ _ _ _ _ => rfl))))))))))) xTb
  have ⟨n, y, hn, r, v, yS, hf, _, yTb, yT, yC, yTc, yU, ys, yo⟩ := key
  exact Exists.intro n (Exists.intro y (And.intro hn (And.intro r (And.intro (yS.trans hf) (And.intro yTb
    (And.intro yT (And.intro yC (And.intro yTc (And.intro yU (And.intro ys yo))))))))))

end Found.Pnp3579

#print axioms Found.Pnp3579.callD_mono
#print axioms Found.Pnp3579.bodyD_le
#print axioms Found.Pnp3579.roundD_run
