/-
  T330 piece 1026. found/Pnp1026 -- V0c is in P_RM and Kannan's language KanZ is at the third level
  (route (a)-3: the inner verifier V0c of Pnp992 reads its parts by fET and sET (Pnp1013), its
  test Q3B equals Q3L (Pnp1020), which is a computed one-bit test (Pnp1023), and its bit read is a
  computed one-bit test (Pnp1013); so V0c is in P_RM, and kan_sig3 of Pnp992 holds without the
  hypothesis that V0c is in P_RM).

  pX, pP, pQ, pD', pD: the parts of V0c. bf_v0c: [V0c m Lf z] is computed when m and Lf are
  computed in unary and pow2 m is polynomially bounded. inPrm_v0c: V0c m Lf is in P_RM. kan_sig3U:
  KanZ m Lf is in SigK 3.
    * pX, pP, pQ, pD', pD; cX, cP, cQ, cD', cD, lX, lP, lQ, four_two, bf_v0c, inPrm_v0c, kan_sig3U.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1023

namespace Found.Pnp1026

open Found.Pnp3 (PE pe pe_mono)
open Found.Pnp9 (pow2)
open Found.Pnp23 (tr)
open Found.Owf219 (CompF cf_comp cf_ext)
open Found.Owf4 (InPrm)
open Found.Pnp261 (fET cf_fET)
open Found.Pnp965 (sET cf_sET)
open Found.Pnp1010 (BF bf_and bf_not)
open Found.Pnp1013 (fET_le sET_le cf_fs)

def pX (z : List Bool) : List Bool := fET (fET (fET z))
def pP (z : List Bool) : List Bool := sET (fET (fET z))
def pQ (z : List Bool) : List Bool := fET (sET (fET z))
def pD' (z : List Bool) : List Bool := sET (sET (fET z))
def pD (z : List Bool) : List Bool := sET z

theorem cX : CompF (fun _ => True) pX := cf_fs (fun z => fET (fET z)) fET (cf_fs fET fET cf_fET cf_fET) cf_fET
theorem cP : CompF (fun _ => True) pP := cf_fs (fun z => fET (fET z)) sET (cf_fs fET fET cf_fET cf_fET) cf_sET
theorem cQ : CompF (fun _ => True) pQ := cf_fs (fun z => sET (fET z)) fET (cf_fs fET sET cf_fET cf_sET) cf_fET
theorem cD' : CompF (fun _ => True) pD' := cf_fs (fun z => sET (fET z)) sET (cf_fs fET sET cf_fET cf_sET) cf_sET
theorem cD : CompF (fun _ => True) pD := cf_sET

theorem lX (z : List Bool) : (pX z).length <= z.length :=
  Nat.le_trans (fET_le _) (Nat.le_trans (fET_le _) (fET_le z))
theorem lP (z : List Bool) : (pP z).length <= z.length :=
  Nat.le_trans (sET_le _) (Nat.le_trans (fET_le _) (fET_le z))
theorem lQ (z : List Bool) : (pQ z).length <= z.length :=
  Nat.le_trans (fET_le _) (Nat.le_trans (sET_le _) (fET_le z))

theorem four_two (n : Nat) : 4 * n = 2 * n + 2 * n := by lib_nat

theorem bf_v0c (m Lf : Nat -> Nat) (cm : CompF (fun _ => True) (fun z => tr (m z.length)))
    (cL : CompF (fun _ => True) (fun z => tr (Lf z.length))) (B : PE)
    (h1 : forall n, pow2 (m n) <= pe B n) (h2 : forall n, pow2 (m n) * (m n + m n + 2) <= pe B n)
    (h3 : forall n, pow2 (m n) + pow2 (m n) + m n + m n + 8 <= pe B n) (h4 : forall n, 4 * n + 12 <= pe B n) :
    BF (fun _ => True) (Found.Pnp992.V0c m Lf) := by
  have cM : CompF (fun _ => True) (fun z => tr (m (pX z).length)) := cf_fs pX _ cX cm
  have cLX : CompF (fun _ => True) (fun z => tr (Lf (pX z).length)) := cf_fs pX _ cX cL
  have hz : forall z, 2 * (pQ z).length + 2 * (pP z).length + 12 <= pe B z.length := fun z => by
    have a : 2 * (pQ z).length + 2 * (pP z).length <= 4 * z.length := by
      rw [four_two]
      exact Nat.add_le_add (Nat.mul_le_mul_left 2 (lQ z)) (Nat.mul_le_mul_left 2 (lP z))
    exact Nat.le_trans (Nat.add_le_add_right a 12) (h4 z.length)
  have bQ := Found.Pnp1023.bf_q3L (fun _ => True) pP pQ pD' pD (fun z => m (pX z).length) (fun z => Lf (pX z).length)
    cP cQ cD' cD cM cLX B (fun z _ => Nat.le_trans (h1 _) (pe_mono _ _ (lX z) B))
    (fun z _ => Nat.le_trans (h2 _) (pe_mono _ _ (lX z) B)) (fun z _ => hz z)
  have bR := Found.Pnp1013.bf_read m pX pP cX cP lX cm B h3
  refine cf_ext _ _ _ (bf_not _ _ (bf_and _ _ _ bQ bR)) (fun z _ => ?_)
  show [Found.Pnp992.V0c m Lf z] = [!(Found.Pnp1020.Q3L (m (pX z).length) (Lf (pX z).length) (pP z) (pQ z) (pD' z) (pD z) &&
    Found.Pnp679.rdW (pP z) (Found.Pnp775.idxB (Found.Pnp775.tkL (m (pX z).length) (pX z))))]
  rw [Found.Pnp1020.q3L_eq]
  rfl

theorem inPrm_v0c (m Lf : Nat -> Nat) (cm : CompF (fun _ => True) (fun z => tr (m z.length)))
    (cL : CompF (fun _ => True) (fun z => tr (Lf z.length))) (B : PE)
    (h1 : forall n, pow2 (m n) <= pe B n) (h2 : forall n, pow2 (m n) * (m n + m n + 2) <= pe B n)
    (h3 : forall n, pow2 (m n) + pow2 (m n) + m n + m n + 8 <= pe B n) (h4 : forall n, 4 * n + 12 <= pe B n) :
    InPrm (Found.Pnp992.V0c m Lf) :=
  Found.Pnp262.inP_of_comp (fun z => [Found.Pnp992.V0c m Lf z])
    (Found.Owf307.comp_of_cf _ (bf_v0c m Lf cm cL B h1 h2 h3 h4))

theorem kan_sig3U (m Lf : Nat -> Nat) (cm : CompF (fun _ => True) (fun z => tr (m z.length)))
    (cL : CompF (fun _ => True) (fun z => tr (Lf z.length))) (B b : PE)
    (h1 : forall n, pow2 (m n) <= pe B n) (h2 : forall n, pow2 (m n) * (m n + m n + 2) <= pe B n)
    (h3 : forall n, pow2 (m n) + pow2 (m n) + m n + m n + 8 <= pe B n) (h4 : forall n, 4 * n + 12 <= pe B n)
    (hb : forall n, pow2 (m n) + pow2 (m n) + (Lf n + 3) <= pe b n)
    (hh : forall n, pow2 (Lf n + 1) <= pow2 (pow2 (m n))) : Found.Pnp914.SigK 3 (Found.Pnp989.KanZ m Lf) :=
  Found.Pnp992.kan_sig3 m Lf b hb hh (inPrm_v0c m Lf cm cL B h1 h2 h3 h4)

end Found.Pnp1026

#print axioms Found.Pnp1026.cX
#print axioms Found.Pnp1026.cP
#print axioms Found.Pnp1026.cQ
#print axioms Found.Pnp1026.cD'
#print axioms Found.Pnp1026.cD
#print axioms Found.Pnp1026.lX
#print axioms Found.Pnp1026.lP
#print axioms Found.Pnp1026.lQ
#print axioms Found.Pnp1026.four_two
#print axioms Found.Pnp1026.bf_v0c
#print axioms Found.Pnp1026.inPrm_v0c
#print axioms Found.Pnp1026.kan_sig3U
