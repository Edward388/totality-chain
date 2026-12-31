/-
  T330 piece 3196. found/Pnp3196 -- chain 3, step C3-7 s4 (TLA9f-18d, route R2): the value bound of the list equality
  test eqLT (Pnp3066). The comparison state (flag, rest) of the listrec starts at (true, revS b) and each step replaces
  rest by its tail, so the rest keeps entries at most M and length at most N (st_inv). Each step stepE satisfies the
  value bound when the compared entry is at most M (vb_stepE: an and of the flag with a beq of the entry and the head,
  and the tail), so eqLT satisfies the value bound when the entries of both lists are at most M, their lengths at most
  N <= M and the state code bound cE M N <= W (vb_eqLT).
    * allB_lcTl, len_lcTl, hd_le, cE, codeE, st_inv, vb_stepE, vb_eqLT.
  CIC dependence: none.
-/
import found.Pnp3195
import found.Pnp3066
import found.Pnp3165
import found.Pnp3004
import found.Pnp3003
namespace Found.Pnp3196
set_option autoImplicit false
open Found.Owf140 (enc_len)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2989 (hdT tlT revS den_len den_rev)
open Found.Pnp2999 (cvB_le)
open Found.Pnp3001 (VB)
open Found.Pnp3002 (nb bb vb_and vb_beq)
open Found.Pnp3003 (vb_len)
open Found.Pnp3004 (vb_rev rec_inv)
open Found.Pnp3005 (allB cL codeL allB_revS len_revS)
open Found.Pnp3066 (SE stepE eqLT)
open Found.Pnp3165 (vb_hd vb_tl)

theorem allB_lcTl (M : Nat) : forall l : List Nat, allB M l -> allB M (lcase ([] : List Nat) (fun _ tl => tl) l)
  | [], _ => True.intro
  | _ :: _, h => h.2

theorem len_lcTl : forall l : List Nat, (lcase ([] : List Nat) (fun _ tl => tl) l).length <= l.length
  | [] => Nat.le_refl 0
  | _ :: tl => Nat.le_succ tl.length

theorem hd_le (M : Nat) : forall l : List Nat, allB M l -> Nat.le (lcase (0 : Nat) (fun x _ => x) l) M
  | [], _ => Nat.zero_le M
  | _ :: _, h => h.1

/-- the code bound of a comparison state. -/
def cE (M N : Nat) : Nat := 8 + 8 + 2 + cL M N

theorem codeE (M N : Nat) (s : Ty.D SE) (hs : allB M s.2) (hn : s.2.length <= N) :
    (cV (vc SE s)).length <= cE M N := by
  show (Found.Pnp4.enc (cV (vc .bool s.1)) (cV (vc (.list .nat) s.2))).length <= _
  rw [enc_len]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (cvB_le s.1) (cvB_le s.1)) (Nat.le_refl 2)) (codeL M N s.2 hs hn)

section
variable {G : List Ty}

/-- the comparison states keep their rest bounded. -/
theorem st_inv (r : Env G) (M N : Nat) (u : Bool) (R : List Nat) (hR : allB M R) (hRN : R.length <= N) :
    forall tl : List Nat,
      allB M (lrec ((u, R) : Ty.D SE) (fun x tl s => den (G := SE :: .nat :: .list .nat :: G) stepE
        (Env.cons (t := SE) s (Env.cons (t := .nat) x (Env.cons (t := .list .nat) tl r)))) tl).2 /\
      (lrec ((u, R) : Ty.D SE) (fun x tl s => den (G := SE :: .nat :: .list .nat :: G) stepE
        (Env.cons (t := SE) s (Env.cons (t := .nat) x (Env.cons (t := .list .nat) tl r)))) tl).2.length <= N
  | [] => ⟨hR, hRN⟩
  | _ :: tl =>
    ⟨allB_lcTl M _ (st_inv r M N u R hR hRN tl).1, Nat.le_trans (len_lcTl _) (st_inv r M N u R hR hRN tl).2⟩

/-- **one comparison step satisfies the value bound.** -/
theorem vb_stepE (M N W : Nat) (h8 : 8 <= W) (hM : 6 * M + 2 <= W) (hL : cL M N <= W) (hE : cE M N <= W)
    (s : Ty.D SE) (x : Nat) (tl : List Nat) (r : Env G) (hs : allB M s.2) (hsn : s.2.length <= N) (hx : x <= M) :
    VB W (G := SE :: .nat :: .list .nat :: G) stepE (Env.cons (t := SE) s (Env.cons (t := .nat) x (Env.cons (t := .list .nat) tl r))) := by
  have vS0 : VB W (G := SE :: .nat :: .list .nat :: G) (.var .z) (Env.cons (t := SE) s (Env.cons (t := .nat) x (Env.cons (t := .list .nat) tl r))) := Nat.le_trans (codeE M N s hs hsn) hE
  have vS1 : VB W (G := SE :: .nat :: .list .nat :: G) (.fst (.var .z)) (Env.cons (t := SE) s (Env.cons (t := .nat) x (Env.cons (t := .list .nat) tl r))) := ⟨by exact bb W h8 _, vS0⟩
  have vS2 : VB W (G := SE :: .nat :: .list .nat :: G) (.snd (.var .z)) (Env.cons (t := SE) s (Env.cons (t := .nat) x (Env.cons (t := .list .nat) tl r))) :=
    ⟨by exact Nat.le_trans (codeL M N s.2 hs hsn) hL, vS0⟩
  have vx : VB W (G := SE :: .nat :: .list .nat :: G) (.var (.s .z)) (Env.cons (t := SE) s (Env.cons (t := .nat) x (Env.cons (t := .list .nat) tl r))) := by exact nb M W hM x hx
  have v0 : VB W (G := SE :: .nat :: .list .nat :: G) .zero (Env.cons (t := SE) s (Env.cons (t := .nat) x (Env.cons (t := .list .nat) tl r))) := by exact nb M W hM 0 (Nat.zero_le M)
  have vh := vb_hd W .zero (.snd (.var .z)) (Env.cons (t := SE) s (Env.cons (t := .nat) x (Env.cons (t := .list .nat) tl r))) v0 vS2
  have vq := vb_beq M W h8 hM (.var (.s .z)) (hdT .zero (.snd (.var .z))) (Env.cons (t := SE) s (Env.cons (t := .nat) x (Env.cons (t := .list .nat) tl r))) vx vh (by exact hx) (by exact hd_le M s.2 hs)
  have va := vb_and W h8 _ _ (Env.cons (t := SE) s (Env.cons (t := .nat) x (Env.cons (t := .list .nat) tl r))) vS1 vq
  have vt := vb_tl W (.snd (.var .z)) (Env.cons (t := SE) s (Env.cons (t := .nat) x (Env.cons (t := .list .nat) tl r))) vS2
  refine ⟨?_, va, vt⟩
  have hc : forall u : Bool, (cV (vc SE ((u, lcase ([] : List Nat) (fun _ tl => tl) s.2) : Ty.D SE))).length <= W :=
    fun u => Nat.le_trans (codeE M N _ (allB_lcTl M s.2 hs) (Nat.le_trans (len_lcTl s.2) hsn)) hE
  exact hc _

/-- **the value bound of the list equality test.** -/
theorem vb_eqLT (M N W : Nat) (h8 : 8 <= W) (hM : 6 * M + 2 <= W) (hL : cL M N <= W) (hE : cE M N <= W) (hNM : N <= M)
    (a b : Tm G (.list .nat)) (r : Env G) (va : VB W a r) (vb : VB W b r)
    (haB : allB M (den a r)) (haN : (den a r).length <= N) (hbB : allB M (den b r)) (hbN : (den b r).length <= N) :
    VB W (eqLT a b) r := by
  have hsa : 6 * (den a r).length + 2 <= W :=
    Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 6 (Nat.le_trans haN hNM)) 2) hM
  have hsb : 6 * (den b r).length + 2 <= W :=
    Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 6 (Nat.le_trans hbN hNM)) 2) hM
  have hla : Nat.le (den (Found.Pnp2989.lenT a) r) M :=
    Eq.mpr (congrArg (fun z => Nat.le z M) (den_len a r)) (Nat.le_trans haN hNM)
  have hlb : Nat.le (den (Found.Pnp2989.lenT b) r) M :=
    Eq.mpr (congrArg (fun z => Nat.le z M) (den_len b r)) (Nat.le_trans hbN hNM)
  have vlen := vb_beq M W h8 hM _ _ r (vb_len (W := W) a r va hsa) (vb_len (W := W) b r vb hsb) hla hlb
  have hRB : allB M (den (Found.Pnp2989.revT b) r) := Eq.mpr (congrArg (allB M) (den_rev b r)) (allB_revS M _ hbB)
  have hRN : (den (Found.Pnp2989.revT b) r).length <= N :=
    Eq.mpr (congrArg (fun l : List Nat => l.length <= N) (den_rev b r)) (Nat.le_trans (Nat.le_of_eq (len_revS _)) hbN)
  have vZ : VB W (G := G) (.pair .tt (Found.Pnp2989.revT b)) r :=
    ⟨Nat.le_trans (codeE M N (true, den (Found.Pnp2989.revT b) r) hRB hRN) hE, by exact bb W h8 true, vb_rev (W := W) b r vb⟩
  have hst := st_inv r M N true (den (Found.Pnp2989.revT b) r) hRB hRN
  have vL : VB W (G := G) (.listrec a (.pair .tt (Found.Pnp2989.revT b)) stepE) r :=
    ⟨Nat.le_trans (codeE M N _ (hst (den a r)).1 (hst (den a r)).2) hE, va, vZ,
      rec_inv _ (fun l : List Nat => allB M l)
        (fun x tl h => vb_stepE M N W h8 hM hL hE _ x tl r (hst tl).1 (hst tl).2 h.1)
        (fun _ _ h => h.2) (den a r) haB⟩
  exact vb_and W h8 _ _ r vlen ⟨by exact bb W h8 _, vL⟩

end

end Found.Pnp3196

#print axioms Found.Pnp3196.allB_lcTl
#print axioms Found.Pnp3196.len_lcTl
#print axioms Found.Pnp3196.hd_le
#print axioms Found.Pnp3196.codeE
#print axioms Found.Pnp3196.st_inv
#print axioms Found.Pnp3196.vb_stepE
#print axioms Found.Pnp3196.vb_eqLT
