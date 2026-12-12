/-
  T330 piece 1032. found/Pnp1032 -- Kannan's bound on the register machine (route (a)-3: for every
  polynomial bound pe e on the encoding length of circuits, with m n the ceiling logarithm of
  pe e n + 1 (Pnp1029), the language KanZ m (pe e) is at the third level of the hierarchy
  (Pnp1026) and on every length n with m n <= n no circuit of encoding length at most pe e n
  computes it (Pnp989)).

  cf_pe: tr (pe e |z|) is computed. mK: the parameter. kannan_rm: some L in SigK 3 has no circuit
  of encoding length at most pe e n on every length n with m n <= n.
    * mK, Pp, BK; cf_pe, cf_mK, pow_mK, mK_lt, e13, e14, kannan_rm.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1030
import found.Pnp989

namespace Found.Pnp1032

open Found.Pnp3 (PE pe pe_mono)
open Found.Pnp9 (pow2)
open Found.Pnp23 (tr)
open Found.Owf219 (CompF cf_comp cf_ext)
open Found.Pnp1029 (clS clS_le clS_up)

theorem cf_pe (e : PE) : CompF (fun _ => True) (fun z => tr (pe e z.length)) :=
  cf_ext _ _ _ (cf_comp (fun _ => True) Found.Owf220.IsU (fun z => tr z.length) _ (Found.Owf222.cf_len _)
      (Found.Owf220.cf_poly e) (fun z _ => Exists.intro _ rfl))
    (fun z _ => by show tr (pe e z.length) = tr (pe e (tr z.length).length); rw [Found.Owf147.tr_len])

def mK (e : PE) (n : Nat) : Nat := clS (pe e n + 1) (pe e n + 1)

theorem cf_mK (e : PE) : CompF (fun _ => True) (fun z => tr (mK e z.length)) :=
  Found.Pnp1029.cf_clg (fun _ => True) (fun z => pe e z.length + 1)
    (cf_ext _ _ _ (Found.Owf274.cf_app2 _ _ _ (cf_pe e) (Found.Owf274.cf_one _))
      (fun z _ => (Found.Owf195.tr_app _ _).symm)) (.add (.mul (.c 8) e) (.c 16))
    (fun z _ => Nat.le_of_eq (by show 8 * (pe e z.length + 1) + 8 = 8 * pe e z.length + 16; lib_nat))

/-- P = 2 E + 3 bounds pow2 (mK e n). -/
def Pp (e : PE) : PE := .add (.mul (.c 2) e) (.c 3)

def BK (e : PE) : PE :=
  .add (.mul (Pp e) (.add (.mul (.c 2) (Pp e)) (.c 2))) (.add (.mul (.c 4) (Pp e)) (.add (.mul (.c 4) .x) (.c 20)))

theorem pow_mK (e : PE) (n : Nat) : pow2 (mK e n) <= pe (Pp e) n := by
  refine Nat.le_trans (clS_up _) (Nat.le_of_eq ?_)
  show pe e n + 1 + (pe e n + 1) + 1 = 2 * pe e n + 3
  lib_nat

theorem mK_lt (e : PE) (n : Nat) : mK e n <= pe (Pp e) n :=
  Nat.le_trans (Nat.le_of_lt (Found.Pnp310.lt_pow2 _)) (pow_mK e n)

theorem e13 (P : Nat) : 2 * P + 2 = P + P + 2 := by lib_nat
theorem e14 (P : Nat) : 4 * P + 8 = P + P + P + P + 8 := by lib_nat

theorem kannan_rm (e : PE) : Exists fun L : List Bool -> Bool => Found.Pnp914.SigK 3 L /\
    forall n k (C : Found.Pnp679.Circ) (o : Nat), mK e n + k = n -> (Found.Pnp760.encD C o).length <= pe e n ->
      Not (forall x : List Bool, x.length = n -> Found.Pnp679.rdW (Found.Pnp679.evalC (Found.Pnp191.asg x) C) o =
        L x) := by
  have hh : forall n, pow2 (pe e n + 1) <= pow2 (pow2 (mK e n)) := fun n =>
    Found.Pnp208.pow2_mono _ _ (clS_le (pe e n + 1))
  refine ⟨Found.Pnp989.KanZ (mK e) (pe e), ?_, fun n k C o hk hl => Found.Pnp989.kanZ_hard (mK e) (pe e) n k hk (hh n) C o hl⟩
  refine Found.Pnp1026.kan_sig3U (mK e) (pe e) (cf_mK e) (cf_pe e) (BK e) (.add (.mul (.c 5) e) (.c 9))
    (fun n => ?_) (fun n => ?_) (fun n => ?_) (fun n => ?_) (fun n => ?_) hh
  · -- pow2 m <= P <= 4 P <= pe (BK e) n
    refine Nat.le_trans (pow_mK e n) (Nat.le_trans ?_ (Nat.le_add_left _ _))
    refine Nat.le_trans ?_ (Nat.le_add_right _ _)
    show pe (Pp e) n <= 4 * pe (Pp e) n
    rw [show 4 * pe (Pp e) n = pe (Pp e) n + 3 * pe (Pp e) n by lib_nat]
    exact Nat.le_add_right _ _
  · refine Nat.le_trans ?_ (Nat.le_add_right _ _)
    show pow2 (mK e n) * (mK e n + mK e n + 2) <= pe (Pp e) n * (2 * pe (Pp e) n + 2)
    rw [e13]
    exact Nat.mul_le_mul (pow_mK e n) (Nat.add_le_add_right (Nat.add_le_add (mK_lt e n) (mK_lt e n)) 2)
  · refine Nat.le_trans ?_ (Nat.le_add_left _ _)
    show _ <= 4 * pe (Pp e) n + (4 * n + 20)
    refine Nat.le_trans ?_ (Nat.le_trans (Nat.le_of_eq (e14 _).symm) (Nat.add_le_add_left (Nat.le_add_left 8 _) _))
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (pow_mK e n) (pow_mK e n)) (mK_lt e n))
      (mK_lt e n)) 8
  · refine Nat.le_trans ?_ (Nat.le_add_left _ _)
    show 4 * n + 12 <= 4 * pe (Pp e) n + (4 * n + 20)
    exact Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right 12 8) _) (Nat.le_add_left _ _)
  · show pow2 (mK e n) + pow2 (mK e n) + (pe e n + 3) <= 5 * pe e n + 9
    refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (pow_mK e n) (pow_mK e n)) _) (Nat.le_of_eq ?_)
    show 2 * pe e n + 3 + (2 * pe e n + 3) + (pe e n + 3) = 5 * pe e n + 9
    lib_nat

end Found.Pnp1032

#print axioms Found.Pnp1032.cf_pe
#print axioms Found.Pnp1032.cf_mK
#print axioms Found.Pnp1032.pow_mK
#print axioms Found.Pnp1032.mK_lt
#print axioms Found.Pnp1032.e13
#print axioms Found.Pnp1032.e14
#print axioms Found.Pnp1032.kannan_rm
