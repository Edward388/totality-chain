/-
  T330 piece 3224. found/Pnp3224 -- H67 route (i), MagU piece MU3c-28b-6r15e: the round loop with every size hypothesis
  proved. With S := SShP the size hypotheses of cf_loopG5 (Pnp3213) hold with QK = QM := x (hK_shP, Pnp3217; hy_full,
  Pnp3223), QP := 37x + 6 (hpb_full, Pnp3222), QE := envF (hE_full, Pnp3223) and the width QW := candW + (6x + 2) + x + 8
  (QWl). So under NPinP, kept as a theorem hypothesis, the old round loop is one register program (cf_loopG6) assuming
  only: the point program Pt, the start shape hst, a step-invariant Inv whose states have SShP and polynomial length (hb).
    * P37, envFPE, candPE, QWl, pe lemmas, cf_loopG6.
  CIC dependence: none.
-/
import found.Pnp3213
import found.Pnp3223
namespace Found.Pnp3224
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Pnp3 (PE pe)
open Found.Pnp9 (pow2)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp614 (cList)
open Found.Owf219 (CompF)
open Found.Owf215 (iterL)
open Found.Pnp3028 (CT)
open Found.Pnp3033 (roundT)
open Found.Pnp3052 (GR)
open Found.Pnp3067 (stepR)
open Found.Pnp3069 (st)
open Found.Pnp3075 (InvP)
open Found.Pnp3077 (yaS)
open Found.Pnp3078 (xsS c0S ysS)
open Found.Pnp3102 (usOf2)
open Found.Pnp3105 (Fr2)
open Found.Pnp3108 (revL ptL)
open Found.Pnp3112 (seedL)
open Found.Pnp3160 (ctxG selS)
open Found.Pnp3166 (QF)
open Found.Pnp3176 (QF0)
open Found.Pnp3192 (TP SSh)
open Found.Pnp3208 (SShP)
open Found.Pnp3210 (BdT)
open Found.Pnp3213 (cf_loopG5)

def P37 : PE := .add (.mul (.c 37) .x) (.c 6)
def envFPE : PE := .add (.add (.mul (.c 2) .x) (.mul (.c 2) (.add (.mul .x (.add (.mul (.c 2)
  (.add (.add (.mul (.c 36) .x) (.c 6)) P37)) (.c 2))) (.c 2)))) (.c 6)
def BPPE : PE := .add (.add (.add (.add (.mul .x (.add (.add (.c 8) (.c 8)) (.c 2))) (.c 2))
  (.add (.mul .x (.add (.add (.c 8) (.c 8)) (.c 2))) (.c 2))) (.c 2)) P37
def candPE : PE := .add (.mul .x (.add (.add BPPE BPPE) (.c 2))) (.c 2)
def QWl : PE := .add candPE (.add (.add (.add (.mul (.c 6) .x) (.c 2)) .x) (.c 8))

theorem pe_P37 (n : Nat) : pe P37 n = 37 * n + 6 := rfl
theorem pe_envF (n : Nat) : pe envFPE n = Found.Pnp3223.envF n := rfl
theorem pe_cand (n : Nat) : pe candPE n = Found.Pnp3051.candW n n (37 * n + 6) := rfl
theorem pe_QWl (n : Nat) : pe QWl n = Found.Pnp3051.candW n n (37 * n + 6) + ((6 * n + 2 + n) + 8) := rfl

theorem w_cand (n : Nat) : Found.Pnp3051.candW n n (37 * n + 6) <= pe QWl n := Nat.le_add_right _ _
theorem w_x (n : Nat) : n <= pe QWl n :=
  Nat.le_trans (Nat.le_add_left n (6 * n + 2)) (Nat.le_trans (Nat.le_add_right _ 8) (Nat.le_add_left _ _))
theorem w_8 (n : Nat) : 8 <= pe QWl n := Nat.le_trans (Nat.le_add_left 8 _) (Nat.le_add_left _ _)
theorem w_M (n : Nat) : 6 * n + 2 <= pe QWl n :=
  Nat.le_trans (Nat.le_add_right _ n) (Nat.le_trans (Nat.le_add_right _ 8) (Nat.le_add_left _ _))

/-- **the old round loop is one register program under NPinP, with every size hypothesis proved.** -/
theorem cf_loopG6 (hpN : Found.Pnp3035.NPinP) (R : List Bool -> Prop) (Pt : List Bool -> List Bool)
    (Bh2 : PE) (hB2 : forall k, 18 <= pe Bh2 k) (cPt : CompF (fun _ => True) Pt)
    (hPt : forall s, SShP s -> forall y, Pt (enc (c0S s) y) = cV (vc TP ((ptL (P := .list .bool) (fun z => z)) (enc (c0S s) y))))
    (x0 jf : List Bool -> List Bool) (jl : List Bool -> Nat) (cx : CompF R x0) (cj : CompF R jf)
    (hjn : forall z, R z -> jf z = tr (jl z)) (B : PE) (Inv : List Bool -> List Bool -> Prop)
    (h0 : forall z, R z -> Inv z (x0 z))
    (hs : forall z, R z -> forall s, Inv z s -> Inv z (stepR (Fr2 QF (ptL (P := .list .bool) (fun z => z))) s))
    (hst : forall z, R z -> Exists fun M : Nat => Exists fun T : List Bool => Exists fun n : Nat => Exists fun L : Nat => Exists fun l : Nat =>
      Exists fun hh : Nat => Exists fun gs : List (List Bool) => Exists fun rest : List Bool =>
      Exists fun pts : List (List Bool) =>
        x0 z = (st (cList (fun x => x) (seedL tr M)) (enc T (enc (tr n) (enc (tr L) (enc (tr l) (ctxG hh gs rest))))) (enc (cList (fun x => x) pts) []) (cV (vc (CT TP) (((0 : Nat), []) : Ty.D (CT TP))))) /\ M <= gs.length /\ 0 < gs.length /\
        (forall m, m < gs.length -> Exists fun ws : List (List Bool) => selS gs m = cList (fun x => x) ws) /\
        (forall y, List.Mem y pts -> pow2 y.length = T.length))
    (hb : forall z, R z -> forall s, Inv z s -> SShP s /\ s.length <= pe B z.length) :
    CompF R (fun z => iterL (stepR (Fr2 QF (ptL (P := .list .bool) (fun z => z)))) (jl z) (x0 z)) :=
  cf_loopG5 hpN R SShP Pt Bh2 hB2 cPt (fun s h => Found.Pnp3208.sshP_ssh s h) hPt QWl .x envFPE .x P37
    (fun s h => Found.Pnp3217.hK_shP QF0 _ s h)
    (fun s h => Found.Pnp3222.hpb_full QF0 s h)
    (fun s _ => w_cand s.length)
    (fun s h => And.intro (Nat.le_trans (Found.Pnp3223.hy_full s h).1 (w_x s.length)) (Found.Pnp3223.hy_full s h).2)
    (fun s _ => w_8 s.length) (fun s _ => w_M s.length)
    (fun s h => Found.Pnp3223.hE_full QF0 s h)
    x0 jf jl cx cj hjn B Inv h0 hs hst hb

end Found.Pnp3224

#print axioms Found.Pnp3224.pe_P37
#print axioms Found.Pnp3224.pe_envF
#print axioms Found.Pnp3224.pe_cand
#print axioms Found.Pnp3224.pe_QWl
#print axioms Found.Pnp3224.w_cand
#print axioms Found.Pnp3224.w_x
#print axioms Found.Pnp3224.w_8
#print axioms Found.Pnp3224.w_M
#print axioms Found.Pnp3224.cf_loopG6
