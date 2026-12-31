/-
  T330 piece 3506. found/Pnp3506 -- chain 3, step c5d-13b: value bounds for the power ppT and the degree sum dET.
  ppT p j folds multiplication by p from 1, so after i steps it holds pp p i (st_pp); it stays below W when p and j do,
  p is at most M and every pp p i with i at most j is at most M (vb_ppT). dET k E adds k pp (k+1) i for i below E, so
  after i steps it holds dE k i (st_dE). It stays below W when k and E do, k+1 and E are at most M, and every
  pp (k+1) i and dE k i with i at most E is at most M (vb_dET).
    * st_pp, vb_ppT, dE_step, st_dE, vb_dET.
  CIC dependence: none.
-/
import found.Pnp3504
namespace Found.Pnp3506
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2986 (addT den_add)
open Found.Pnp2987 (ren den_ren nrec_congr)
open Found.Pnp3001 (VB)
open Found.Pnp3048 (mulT den_mulT)
open Found.Pnp3306 (wk2 agree_wk2)
open Found.Pnp3307 (ppT pp_nrec den_ppT dET dE_nrec den_dET)

variable {G : List Ty}

theorem st_pp (p : Tm G .nat) (r : Env G) (i : Nat) :
    nrec (den (G := G) (.succ .zero) r) (fun i acc => den (G := Ty.nat :: Ty.nat :: G) (mulT (ren p wk2) (.var .z))
      (.cons (t := .nat) acc (.cons (t := .nat) i r))) i = LibAccLucasB.pp (den p r) i :=
  (nrec_congr (1 : Nat) _ (fun _ acc => Nat.mul (den p r) acc)
    (fun i acc => (den_mulT _ _ _).trans (congrArg (fun x => Nat.mul x acc)
      (den_ren p wk2 r _ (agree_wk2 (a := .nat) (b := .nat) r acc i)))) i).trans (pp_nrec (den p r) i)

/-- **the power pp.** -/
theorem vb_ppT (M V : Nat) (h3 : 3 * (6 * M + 2) + 2 <= V) (p j : Tm G .nat) (r : Env G) (hp : VB V p r)
    (hj : VB V j r) (hpM : Nat.le (den p r) M)
    (hpp : forall i, Nat.le i (den j r) -> Nat.le (LibAccLucasB.pp (den p r) i) M) : VB V (ppT p j) r := by
  have hM : 6 * M + 2 <= V := Found.Pnp3159.le3 (6 * M + 2) V h3
  refine ⟨?_, hj, ⟨Found.Pnp3002.nb M V hM 1 (hpp 0 (Nat.zero_le _)), Found.Pnp3002.nb M V hM 0 (Nat.zero_le M)⟩,
    fun i hi => ?_⟩
  · exact Eq.mpr (congrArg (fun x : Nat => (cV (vcN x)).length <= V) (den_ppT p j r))
      (Found.Pnp3002.nb M V hM _ (hpp _ (Nat.le_refl _)))
  · have hiM : Nat.le (LibAccLucasB.pp (den p r) i) M := hpp i (Nat.le_of_lt hi)
    have hden : den (ren p wk2) (Env.cons (t := .nat) (LibAccLucasB.pp (den p r) i) (Env.cons (t := .nat) i r)) = den p r :=
      den_ren p wk2 r _ (agree_wk2 (a := .nat) (b := .nat) r _ i)
    rw [st_pp p r i]
    exact Found.Pnp3163.vb_mulT M V h3 (ren p wk2) (.var .z) _
      (Found.Pnp3011.vb_ren V p wk2 r _ (agree_wk2 (a := .nat) (b := .nat) r _ i) hp)
      (Found.Pnp3002.nb M V hM _ hiM)
      (Eq.mpr (congrArg (fun x : Nat => Nat.le x M) hden) hpM)
      (Eq.mpr (congrArg (fun x : Nat => Nat.le (Nat.mul x (LibAccLucasB.pp (den p r) i)) M) hden) (hpp (i + 1) hi))

theorem dE_step (k : Tm G .nat) (r : Env G) (i acc : Nat) :
    den (addT (.var .z) (mulT (ren k wk2) (ppT (.succ (ren k wk2)) (.var (.s .z)))))
      (Env.cons (t := .nat) acc (Env.cons (t := .nat) i r)) = Nat.add acc (Nat.mul (den k r) (LibAccLucasB.pp (Nat.succ (den k r)) i)) := by
  have ek : den (ren k wk2) (Env.cons (t := .nat) acc (Env.cons (t := .nat) i r)) = den k r :=
    den_ren k wk2 r _ (agree_wk2 (a := .nat) (b := .nat) r acc i)
  refine (den_add _ _ _).trans (congrArg (Nat.add acc) ((den_mulT _ _ _).trans ?_))
  refine congr (congrArg Nat.mul ek) ((den_ppT _ _ _).trans ?_)
  exact congrArg (fun x => LibAccLucasB.pp (Nat.succ x) i) ek

theorem st_dE (k : Tm G .nat) (r : Env G) (i : Nat) :
    nrec (den (G := G) .zero r) (fun i acc => den (G := Ty.nat :: Ty.nat :: G)
      (addT (.var .z) (mulT (ren k wk2) (ppT (.succ (ren k wk2)) (.var (.s .z)))))
      (.cons (t := .nat) acc (.cons (t := .nat) i r))) i = LibAccGateDeg.dE (den k r) i :=
  (nrec_congr (0 : Nat) _ _ (dE_step k r) i).trans (dE_nrec (den k r) i)

/-- **the degree sum dE.** -/
theorem vb_dET (M V : Nat) (h3 : 3 * (6 * M + 2) + 2 <= V) (k E : Tm G .nat) (r : Env G) (hk : VB V k r)
    (hE : VB V E r) (hkM : Nat.le (Nat.succ (den k r)) M) (hEM : Nat.le (den E r) M)
    (hpp : forall i, Nat.le i (den E r) -> Nat.le (LibAccLucasB.pp (Nat.succ (den k r)) i) M)
    (hd : forall i, Nat.le i (den E r) -> Nat.le (LibAccGateDeg.dE (den k r) i) M) : VB V (dET k E) r := by
  have hM : 6 * M + 2 <= V := Found.Pnp3159.le3 (6 * M + 2) V h3
  refine ⟨?_, hE, Found.Pnp3002.nb M V hM 0 (Nat.zero_le M), fun i hi => ?_⟩
  · exact Eq.mpr (congrArg (fun x : Nat => (cV (vcN x)).length <= V) (den_dET k E r))
      (Found.Pnp3002.nb M V hM _ (hd _ (Nat.le_refl _)))
  · rw [st_dE k r i]
    have hdi : Nat.le (LibAccGateDeg.dE (den k r) i) M := hd i (Nat.le_of_lt hi)
    have hdi1 : Nat.le (Nat.add (LibAccGateDeg.dE (den k r) i) (Nat.mul (den k r) (LibAccLucasB.pp (Nat.succ (den k r)) i))) M :=
      hd (i + 1) hi
    have hmul : Nat.le (Nat.mul (den k r) (LibAccLucasB.pp (Nat.succ (den k r)) i)) M :=
      Nat.le_trans (Nat.le_add_left _ _) hdi1
    have hkM' : Nat.le (den k r) M := Nat.le_trans (Nat.le_succ _) hkM
    let env : Env (Ty.nat :: Ty.nat :: G) := Env.cons (t := .nat) (LibAccGateDeg.dE (den k r) i) (Env.cons (t := .nat) i r)
    have ek : den (ren k wk2) env = den k r := den_ren k wk2 r _ (agree_wk2 (a := .nat) (b := .nat) r _ i)
    have hrk : VB V (ren k wk2) env := Found.Pnp3011.vb_ren V k wk2 r _ (agree_wk2 (a := .nat) (b := .nat) r _ i) hk
    have hsucc : VB V (Tm.succ (ren k wk2)) env :=
      ⟨Found.Pnp3002.nb M V hM _ (Eq.mpr (congrArg (fun x : Nat => Nat.le (Nat.succ x) M) ek) hkM), hrk⟩
    have hvi : VB V (Tm.var (G := Ty.nat :: Ty.nat :: G) (.s .z)) env :=
      Found.Pnp3002.nb M V hM i (Nat.le_trans (Nat.le_of_lt hi) hEM)
    have hpp' : VB V (ppT (Tm.succ (ren k wk2)) (.var (.s .z))) env :=
      vb_ppT M V h3 (.succ (ren k wk2)) (.var (.s .z)) env hsucc hvi
        (Eq.mpr (congrArg (fun x : Nat => Nat.le (Nat.succ x) M) ek) hkM)
        (fun i' hi' => Eq.mpr (congrArg (fun x : Nat => Nat.le (LibAccLucasB.pp (Nat.succ x) i') M) ek)
          (hpp i' (Nat.le_trans hi' (Nat.le_of_lt hi))))
    have hppd : den (ppT (Tm.succ (ren k wk2)) (.var (.s .z))) env = LibAccLucasB.pp (Nat.succ (den k r)) i :=
      (den_ppT _ _ _).trans (congrArg (fun x => LibAccLucasB.pp (Nat.succ x) i) ek)
    have hm : VB V (mulT (ren k wk2) (ppT (.succ (ren k wk2)) (.var (.s .z)))) env :=
      Found.Pnp3163.vb_mulT M V h3 _ _ env hrk hpp'
        (Eq.mpr (congrArg (fun x : Nat => Nat.le x M) ek) hkM')
        (Eq.mpr (congrArg (fun x : Nat => Nat.le x M) (congr (congrArg Nat.mul ek) hppd)) hmul)
    have hmd : den (mulT (ren k wk2) (ppT (.succ (ren k wk2)) (.var (.s .z)))) env =
        Nat.mul (den k r) (LibAccLucasB.pp (Nat.succ (den k r)) i) :=
      (den_mulT _ _ _).trans (congr (congrArg Nat.mul ek) hppd)
    exact Found.Pnp3002.vb_add M V hM (.var .z) _ env (Found.Pnp3002.nb M V hM _ hdi) hm
      (Eq.mpr (congrArg (fun x : Nat => Nat.le (Nat.add (LibAccGateDeg.dE (den k r) i) x) M) hmd) hdi1)

end Found.Pnp3506

#print axioms Found.Pnp3506.st_pp
#print axioms Found.Pnp3506.vb_ppT
#print axioms Found.Pnp3506.dE_step
#print axioms Found.Pnp3506.st_dE
#print axioms Found.Pnp3506.vb_dET
