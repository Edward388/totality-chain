/-
  T330 piece 3417. found/Pnp3417 -- chain 3, step 18t-11h-20x(b4d-1): the value bounds of the certificate read and of the
  main slot of a MOD gate.
  The certificate ksT tab is the m-th row of the table, read by nthGT; it has value bound W when tab has and the codes
  of m and of the empty list are at most W (vb_ksT). The main slot slotM R tab has time (R + 1)(d + 1), kind (1, (0, 0))
  and the wires pwiresR |S| |ks|. If R + 1, d + 1, their product, |S|, |ks| and |S| + |ks| are at most M,
  3(6M + 2) + 2 and 8 are at most W, R and tab have value bound W and the codes of the current value, of m and of the
  slot are at most W, every value met is at most W (vb_slotM).
    * vb_ksT, vb_slotM.
  CIC dependence: none.
-/
import found.Pnp3416
import found.Pnp3336
import found.Pnp3409
namespace Found.Pnp3417
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2987 (ren den_ren)
open Found.Pnp2989 (lenT den_len)
open Found.Pnp3001 (VB)
open Found.Pnp3046 (numT)
open Found.Pnp3048 (mulT)
open Found.Pnp3306 (wk2 agree_wk2)
open Found.Pnp3332 (pwiresR)
open Found.Pnp3334 (wrTy srTy pwiresRT)
open Found.Pnp3336 (crTy ksT slotM)
open Found.Pnp3404 (cl cr)

variable {G : List Ty}

/-- **the value bound of the certificate read.** -/
theorem vb_ksT (W : Nat) (tab : Tm G (.list (.list (.prod .nat .nat)))) (r : Env G) (c : Ty.D crTy) (m : Ty.D .nat)
    (htab : VB W tab r) (hm : (cV (vc .nat m)).length <= W)
    (hn : (cV (vc (.list (.prod .nat .nat)) ([] : Ty.D (.list (.prod .nat .nat))))).length <= W) :
    VB W (ksT tab) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r)) :=
  Found.Pnp3409.vb_nthGT W .nil (ren tab (wk2 (a := crTy) (b := .nat))) (.var (.s .z)) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r)) hn
    (Found.Pnp3011.vb_ren W tab (wk2 (a := crTy) (b := .nat)) r _ (agree_wk2 (a := crTy) (b := .nat) r c m) htab) hm

theorem six (M W a : Nat) (hM : 6 * M + 2 <= W) (h : a <= M) : 6 * a + 2 <= W :=
  Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 6 h) 2) hM

/-- **the value bound of the main slot of a MOD gate.** -/
theorem vb_slotM (W M : Nat) (h8 : 8 <= W) (h3 : 3 * (6 * M + 2) + 2 <= W) (R : Tm G .nat)
    (tab : Tm G (.list (.list (.prod .nat .nat)))) (r : Env G) (c : Ty.D crTy) (m : Ty.D .nat)
    (hR : VB W R r) (htab : VB W tab r) (hm : (cV (vc .nat m)).length <= W)
    (hn : (cV (vc (.list (.prod .nat .nat)) ([] : Ty.D (.list (.prod .nat .nat))))).length <= W)
    (hc : (cV (vc crTy c)).length <= W)
    (bR : Nat.le (Nat.succ (den R r)) M) (bd : Nat.le (Nat.succ c.2.2) M)
    (bm : Nat.le (Nat.mul (Nat.succ (den R r)) (Nat.succ c.2.2)) M)
    (bS : c.1.length <= M) (bK : (den (ksT tab) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r))).length <= M)
    (bsc : Nat.le (Nat.add c.1.length (den (ksT tab) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r))).length) M)
    (hout : (cV (vc srTy (den (slotM R tab) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r))))).length <= W) :
    VB W (slotM R tab) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r)) := by
  have hM : 6 * M + 2 <= W := Found.Pnp3159.le3 (6 * M + 2) W h3
  have aR := Found.Pnp3011.vb_ren W R (wk2 (a := crTy) (b := .nat)) r _ (agree_wk2 (a := crTy) (b := .nat) r c m) hR
  have eR : den (ren R (wk2 (a := crTy) (b := .nat))) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r)) = den R r := den_ren R _ r _ (agree_wk2 (a := crTy) (b := .nat) r c m)
  have hS1 : VB W (G := crTy :: .nat :: G) (.succ (ren R (wk2 (a := crTy) (b := .nat)))) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r)) :=
    ⟨Nat.le_trans (Nat.le_of_eq (congrArg (fun a : Nat => (cV (vc .nat (Nat.succ a))).length) eR)) (Found.Pnp3002.nb M W hM _ bR), aR⟩
  have c2 := Nat.le_trans (cr (a := .list srTy) (b := .prod (.list wrTy) .nat) c) hc
  have c22 := Nat.le_trans (cr (a := .list wrTy) (b := .nat) c.2) c2
  have hD : VB W (G := crTy :: .nat :: G) (.succ (.snd (.snd (.var .z)))) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r)) :=
    ⟨Found.Pnp3002.nb M W hM _ bd, ⟨c22, ⟨c2, hc⟩⟩⟩
  have hT : VB W (G := crTy :: .nat :: G) (mulT (.succ (ren R (wk2 (a := crTy) (b := .nat)))) (.succ (.snd (.snd (.var .z))))) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r)) :=
    Found.Pnp3163.vb_mulT M W h3 _ _ _ hS1 hD (Nat.le_trans (Nat.le_of_eq (congrArg Nat.succ eR)) bR)
      (Nat.le_trans (Nat.le_of_eq (congrArg (fun a : Nat => Nat.mul (Nat.succ a) (Nat.succ c.2.2)) eR)) bm)
  have o2 := Nat.le_trans (cr (a := .nat) (b := .prod (.prod .nat (.prod .nat .nat)) (.list wrTy)) _) hout
  have o21 := Nat.le_trans (cl (a := .prod .nat (.prod .nat .nat)) (b := .list wrTy) _) o2
  have o212 := Nat.le_trans (cr (a := .nat) (b := .prod .nat .nat) _) o21
  have o22 := Nat.le_trans (cr (a := .prod .nat (.prod .nat .nat)) (b := .list wrTy) _) o2
  have z0 : (cV (vc .nat (0 : Nat))).length <= W := Found.Pnp3002.nb M W hM 0 (Nat.zero_le M)
  have hK := vb_ksT W tab r c m htab hm hn
  have hf : VB W (G := crTy :: .nat :: G) (.fst (.var .z)) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r)) :=
    ⟨Nat.le_trans (cl (a := .list srTy) (b := .prod (.list wrTy) .nat) c) hc, hc⟩
  have hs := Found.Pnp3003.vb_len W (G := crTy :: .nat :: G) (.fst (.var .z)) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r)) hf (six M W _ hM bS)
  have hcL := Found.Pnp3003.vb_len W (ksT tab) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r)) hK (six M W _ hM bK)
  have hsc : Nat.le (Nat.add (den (lenT (G := crTy :: .nat :: G) (.fst (.var .z))) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r))) (den (lenT (ksT tab)) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r)))) M :=
    Nat.le_trans (Nat.le_of_eq (congr (congrArg Nat.add (den_len (G := crTy :: .nat :: G) (.fst (.var .z)) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r))))
      (den_len (ksT tab) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r))))) bsc
  have hoP : (cV (vc (.list wrTy) (pwiresR (den (lenT (G := crTy :: .nat :: G) (.fst (.var .z))) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r)))
      (den (lenT (ksT tab)) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r)))))).length <= W :=
    Nat.le_trans (Nat.le_of_eq (congrArg (fun l : Ty.D (.list wrTy) => (cV (vc (.list wrTy) l)).length)
      (Found.Pnp3334.den_pwiresRT (lenT (G := crTy :: .nat :: G) (.fst (.var .z))) (lenT (ksT tab)) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r))).symm)) o22
  have hP := Found.Pnp3411.vb_pwiresRT W M h8 hM _ _ (Env.cons (t := crTy) c (Env.cons (t := .nat) m r)) hs hcL hsc hoP
  exact ⟨hout, hT, ⟨o2, ⟨o21, Found.Pnp3405.vb_numT W _ 1 h8, ⟨o212, z0, z0⟩⟩, hP⟩⟩

end Found.Pnp3417

#print axioms Found.Pnp3417.vb_ksT
#print axioms Found.Pnp3417.six
#print axioms Found.Pnp3417.vb_slotM
