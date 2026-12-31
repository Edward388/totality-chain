/-
  T330 piece 3507. found/Pnp3507 -- chain 3, step c5d-13c: value bounds for the layer degree EbT and the norm bound BPT.
  maxN a b is a or b, so it is at most M when both are (maxN_le). EbT k t E = max (t k) (max (dE k E) 1) stays below W
  when t k, k+1, E and the powers and degree sums below E are at most M (vb_EbT). BPT n k t E = (8n(k+1))^(EbT k t E)
  stays below W when moreover every power of 8n(k+1) up to the exponent is at most M (vb_BPT).
    * maxN_le, vb_one, vb_eight, vb_EbT, vb_BPT.
  CIC dependence: none.
-/
import found.Pnp3506
namespace Found.Pnp3507
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3001 (VB)
open Found.Pnp3048 (mulT den_mulT)
open Found.Pnp3046 (maxNT den_maxNT)
open Found.Pnp3307 (dET den_dET EbT den_EbT BPT eightT)
open LibAccPrimeList (maxN)

variable {G : List Ty}

theorem maxN_le (a b M : Nat) (ha : a <= M) (hb : b <= M) : maxN a b <= M := by
  unfold maxN
  cases Nat.ble a b
  · exact ha
  · exact hb

theorem vb_one (M V : Nat) (hM : 6 * M + 2 <= V) (h1 : 1 <= M) (r : Env G) : VB V (G := G) (.succ .zero) r :=
  ⟨Found.Pnp3002.nb M V hM 1 h1, Found.Pnp3002.nb M V hM 0 (Nat.zero_le M)⟩

theorem vb_eight (V : Nat) (h : 6 * 8 + 2 <= V) (r : Env G) : VB V (eightT (G := G)) r :=
  ⟨Found.Pnp3002.nb 8 V h 8 (Nat.le_refl 8), Found.Pnp3002.nb 8 V h 7 (Nat.le_succ 7),
   Found.Pnp3002.nb 8 V h 6 (Nat.le_add_right 6 2), Found.Pnp3002.nb 8 V h 5 (Nat.le_add_right 5 3),
   Found.Pnp3002.nb 8 V h 4 (Nat.le_add_right 4 4), Found.Pnp3002.nb 8 V h 3 (Nat.le_add_right 3 5),
   Found.Pnp3002.nb 8 V h 2 (Nat.le_add_right 2 6), Found.Pnp3002.nb 8 V h 1 (Nat.le_add_right 1 7),
   Found.Pnp3002.nb 8 V h 0 (Nat.zero_le 8)⟩

/-- **the layer degree EbT.** -/
theorem vb_EbT (M V : Nat) (h3 : 3 * (6 * M + 2) + 2 <= V) (h8 : 8 <= V) (k t E : Tm G .nat) (r : Env G)
    (hk : VB V k r) (ht : VB V t r) (hE : VB V E r) (htM : Nat.le (den t r) M)
    (htk : Nat.le (Nat.mul (den t r) (den k r)) M) (hkM : Nat.le (Nat.succ (den k r)) M) (hEM : Nat.le (den E r) M)
    (hpp : forall i, Nat.le i (den E r) -> Nat.le (LibAccLucasB.pp (Nat.succ (den k r)) i) M)
    (hd : forall i, Nat.le i (den E r) -> Nat.le (LibAccGateDeg.dE (den k r) i) M) : VB V (EbT k t E) r := by
  have hM : 6 * M + 2 <= V := Found.Pnp3159.le3 (6 * M + 2) V h3
  have h1 : 1 <= M := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) hkM
  have hdM : Nat.le (den (dET k E) r) M := Eq.mpr (congrArg (fun x : Nat => Nat.le x M) (den_dET k E r)) (hd _ (Nat.le_refl _))
  have hmt : Nat.le (den (mulT t k) r) M := Eq.mpr (congrArg (fun x : Nat => Nat.le x M) (den_mulT t k r)) htk
  have hin : Nat.le (den (maxNT (dET k E) (.succ .zero)) r) M :=
    Eq.mpr (congrArg (fun x : Nat => Nat.le x M) (den_maxNT _ _ r)) (maxN_le _ 1 M hdM h1)
  have vin : VB V (maxNT (dET k E) (.succ .zero)) r :=
    Found.Pnp3504.vb_maxNT M V h8 hM _ _ r (Found.Pnp3506.vb_dET M V h3 k E r hk hE hkM hEM hpp hd)
      (vb_one M V hM h1 r) hdM (Found.Pnp3002.nb M V hM _ hin)
  exact Found.Pnp3504.vb_maxNT M V h8 hM _ _ r (Found.Pnp3163.vb_mulT M V h3 t k r ht hk htM htk) vin hmt
    (Found.Pnp3002.nb M V hM _ (Eq.mpr (congrArg (fun x : Nat => Nat.le x M) (den_maxNT _ _ r)) (maxN_le _ _ M hmt hin)))

/-- **the norm bound BPT.** -/
theorem vb_BPT (M V : Nat) (h3 : 3 * (6 * M + 2) + 2 <= V) (h8 : 6 * 8 + 2 <= V) (n k t E : Tm G .nat) (r : Env G)
    (hn : VB V n r) (hk : VB V k r) (ht : VB V t r) (hE : VB V E r) (h8M : 8 <= M)
    (h8n : Nat.le (Nat.mul 8 (den n r)) M) (hb : Nat.le (Nat.mul (Nat.mul 8 (den n r)) (Nat.succ (den k r))) M)
    (htM : Nat.le (den t r) M)
    (htk : Nat.le (Nat.mul (den t r) (den k r)) M) (hkM : Nat.le (Nat.succ (den k r)) M) (hEM : Nat.le (den E r) M)
    (hpp : forall i, Nat.le i (den E r) -> Nat.le (LibAccLucasB.pp (Nat.succ (den k r)) i) M)
    (hd : forall i, Nat.le i (den E r) -> Nat.le (LibAccGateDeg.dE (den k r) i) M)
    (hpw : forall j, Nat.le j (den (EbT k t E) r) ->
      Nat.le (Nat.pow (Nat.mul (Nat.mul 8 (den n r)) (Nat.succ (den k r))) j) M) : VB V (BPT n k t E) r := by
  have hM : 6 * M + 2 <= V := Found.Pnp3159.le3 (6 * M + 2) V h3
  have hV8 : 8 <= V := Nat.le_trans (Nat.le_add_right 8 42) h8
  have v8n : VB V (mulT (eightT (G := G)) n) r :=
    Found.Pnp3163.vb_mulT M V h3 eightT n r (vb_eight V h8 r) hn h8M h8n
  have vsk : VB V (Tm.succ k) r := ⟨Found.Pnp3002.nb M V hM _ hkM, hk⟩
  have h8nM : Nat.le (den (mulT (eightT (G := G)) n) r) M := Eq.mpr (congrArg (fun x : Nat => Nat.le x M) (den_mulT _ _ r)) h8n
  have vbase : VB V (mulT (mulT eightT n) (.succ k)) r :=
    Found.Pnp3163.vb_mulT M V h3 _ _ r v8n vsk h8nM
      (Eq.mpr (congrArg (fun x : Nat => Nat.le (Nat.mul x (Nat.succ (den k r))) M) (den_mulT _ _ r)) hb)
  have hbase : den (mulT (mulT (eightT (G := G)) n) (.succ k)) r = Nat.mul (Nat.mul 8 (den n r)) (Nat.succ (den k r)) :=
    (den_mulT _ _ r).trans (congrArg (fun x => Nat.mul x (Nat.succ (den k r))) (den_mulT _ _ r))
  exact Found.Pnp3504.vb_powNT M V h3 _ _ r vbase (vb_EbT M V h3 hV8 k t E r hk ht hE htM htk hkM hEM hpp hd)
    (fun j hj => Eq.mpr (congrArg (fun x : Nat => Nat.le (Nat.pow x j) M) hbase) (hpw j hj))

end Found.Pnp3507

#print axioms Found.Pnp3507.maxN_le
#print axioms Found.Pnp3507.vb_one
#print axioms Found.Pnp3507.vb_eight
#print axioms Found.Pnp3507.vb_EbT
#print axioms Found.Pnp3507.vb_BPT
