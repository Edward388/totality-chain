/-
  T330 piece 3013. found/Pnp3013 -- cell 3, step C3-7 (s3, TL6p): value bounds for memT and maskT.
  memT j ms satisfies VB W when the numbers j and every entry of ms are at most M with 6M+2 <= W and 8 <= W (vb_mem).
  maskT ms k (K = den k) satisfies VB W when moreover K <= M and the code of K booleans, cB K = 18K+2, is at most W
  (vb_mask): every accumulator of its natrec is a list of j < K booleans (len_accM).
    * cB, codeB, vb_mem, len_accM, vb_mask.
  CIC dependence: none.
-/
import found.Pnp3012
namespace Found.Pnp3013
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2986
open Found.Pnp2963 (V)
open Found.Pnp2987 (ren den_ren)
open Found.Pnp2988 (w3 agree_w3)
open Found.Pnp2996 (memT maskT w2 agree_w2)
open Found.Pnp2999 (nil_len AllLe allLe_of vcL_le cvB_le)
open Found.Pnp3001 (VB)
open Found.Pnp3002 (nb bb vb_or vb_beq)
open Found.Pnp3004 (rec_inv vb_rev)
open Found.Pnp3005 (allB)
open Found.Pnp3011 (vb_ren)

/-- the code bound of at most K booleans. -/
def cB (K : Nat) : Nat := K * (8 + 8 + 2) + 2

theorem codeB (K : Nat) (l : List Bool) (hn : l.length <= K) : (cV (vcL (vc .bool) l)).length <= cB K :=
  Nat.le_trans (vcL_le (vc .bool) 8 l (allLe_of (vc .bool) 8 cvB_le l)) (Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) 2)

/-- **value bound for memT.** -/
theorem vb_mem {G : List Ty} (M W : Nat) (h8 : 8 <= W) (hM : 6 * M + 2 <= W) (j : Tm G .nat) (ms : Tm G (.list .nat))
    (r : Env G) (hj : VB W j r) (hms : VB W ms r) (hjM : Nat.le (den j r) M) (hB : allB M (den ms r)) : VB W (memT j ms) r := by
  refine ⟨bb W h8 _, hms, bb W h8 false, ?_⟩
  refine rec_inv _ (fun u => allB M u) (fun x tl hq => ?_) (fun _ _ hq => hq.2) _ hB
  have hA := agree_w3 Ty.bool Ty.nat (Ty.list Ty.nat) r
    (lrec false (fun a tl acc => den (G := Ty.bool :: Ty.nat :: Ty.list Ty.nat :: G)
      (orT (beqT (ren j (w3 .bool .nat (.list .nat))) (.var (.s .z))) (.var .z))
      (Env.cons (t := Ty.bool) acc (Env.cons (t := Ty.nat) a (Env.cons (t := Ty.list Ty.nat) tl r)))) tl) x tl
  exact vb_or W h8 _ _ _
    (vb_beq M W h8 hM _ _ _ (vb_ren W j _ r _ hA hj) (nb M W hM x hq.1)
      (Eq.mpr (congrArg (fun v => Nat.le v M) (den_ren j _ r _ hA)) hjM) hq.1)
    (bb W h8 _)

theorem len_accM {G : List Ty} (ms : Tm G (.list .nat)) (r : Env G) : forall j : Nat,
    (nrec ([] : List Bool) (fun i acc => den (G := Ty.list Ty.bool :: Ty.nat :: G)
      (.cons (memT (.var (.s .z)) (ren ms (w2 (.list .bool) .nat))) (.var .z))
      (Env.cons (t := Ty.list Ty.bool) acc (Env.cons (t := Ty.nat) i r))) j).length = j
  | 0 => rfl
  | j + 1 => congrArg Nat.succ (len_accM ms r j)

/-- **value bound for maskT.** -/
theorem vb_mask {G : List Ty} (M K W : Nat) (h8 : 8 <= W) (hM : 6 * M + 2 <= W) (hKM : K <= M) (hW : cB K <= W)
    (ms : Tm G (.list .nat)) (k : Tm G .nat) (r : Env G) (hms : VB W ms r) (hkV : VB W k r) (hk : den k r = K)
    (hB : allB M (den ms r)) : VB W (maskT ms k) r := by
  refine vb_rev W _ r ⟨?_, hkV, Nat.le_trans (Nat.le_of_eq nil_len) (Nat.le_trans (Nat.le_add_left 2 _) hW), fun j hj => ?_⟩
  · exact Nat.le_trans (codeB K _ (Nat.le_of_eq ((len_accM ms r (den k r)).trans hk))) hW
  · have hjK : j + 1 <= K := Nat.le_trans hj (Nat.le_of_eq hk)
    have hA := agree_w2 (Ty.list Ty.bool) Ty.nat r
      (nrec ([] : List Bool) (fun i acc => den (G := Ty.list Ty.bool :: Ty.nat :: G)
        (.cons (memT (.var (.s .z)) (ren ms (w2 (.list .bool) .nat))) (.var .z))
        (Env.cons (t := Ty.list Ty.bool) acc (Env.cons (t := Ty.nat) i r))) j) j
    have hjM : j <= M := Nat.le_trans (Nat.le_of_succ_le hjK) hKM
    refine ⟨Nat.le_trans (codeB K _ (Nat.le_trans (Nat.le_of_eq (congrArg Nat.succ (len_accM ms r j))) hjK)) hW, ?_,
      Nat.le_trans (codeB K _ (Nat.le_trans (Nat.le_of_eq (len_accM ms r j)) (Nat.le_of_succ_le hjK))) hW⟩
    exact vb_mem M W h8 hM _ _ _ (nb M W hM j hjM) (vb_ren W ms _ r _ hA hms) hjM
      (Eq.mpr (congrArg (allB M) (den_ren ms _ r _ hA)) hB)

end Found.Pnp3013

#print axioms Found.Pnp3013.codeB
#print axioms Found.Pnp3013.vb_mem
#print axioms Found.Pnp3013.len_accM
#print axioms Found.Pnp3013.vb_mask
