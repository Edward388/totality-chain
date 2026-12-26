/-
  T330 piece 3179. found/Pnp3179 -- chain 3, step C3-7 s4 (TLA9f-16z1, route R2): the value bound of the ragged sum.
  The ragged-sum fold steps rstep on states (bs, o): bs is the unused part of b (entries at most A) and o the sums so
  far (entries at most M when A + A <= M). Along any list tl of entries at most A the fold state keeps these bounds with
  |o| <= |tl| (accP). One fold step stepRT satisfies the value bound on such states (vb_stepRT), and so does addRT a b
  when the entries of a and b are at most A, their lengths at most N, A + A <= M and W covers 6M + 2 and
  cPP M N = 3 cL M N + 2 (vb_addRT).
    * P0, rstepP, accP, cPP, codePP, allB_addRS, len_addRS, acc_add, vb_stepRT, vb_addRT.
  CIC dependence: none.
-/
import found.Pnp3177
namespace Found.Pnp3179
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Owf140 (enc_len)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2986 (addT)
open Found.Pnp2989 (revT den_rev revS appT den_app)
open Found.Pnp3001 (VB)
open Found.Pnp3002 (nb vb_add)
open Found.Pnp3004 (rec_inv vb_rev)
open Found.Pnp3005 (allB cL codeL allB_mono allB_revS len_revS)
open Found.Pnp3055 (lrec_congr)
open Found.Pnp3134 (addRS rstep stepRT stepRT_val addRT den_addRT)

section
variable (A M N : Nat)

/-- the bounds of a ragged-sum fold state after k steps. -/
def P0 (bs o : List Nat) (k : Nat) : Prop := allB A bs /\ bs.length <= N /\ allB M o /\ o.length <= k

theorem rstepP (hAA : A + A <= M) (x : Nat) (hx : x <= A) (bs o : List Nat) (k : Nat) (h : P0 A M N bs o k) :
    P0 A M N (rstep x (bs, o)).1 (rstep x (bs, o)).2 (k + 1) := by
  have hAM : A <= M := Nat.le_trans (Nat.le_add_right A A) hAA
  cases bs with
  | nil => exact ⟨True.intro, Nat.zero_le N, ⟨Nat.le_trans hx hAM, h.2.2.1⟩, Nat.succ_le_succ h.2.2.2⟩
  | cons y ys =>
    exact ⟨h.1.2, Nat.le_trans (Nat.le_succ _) h.2.1, ⟨Nat.le_trans (Nat.add_le_add hx h.1.1) hAA, h.2.2.1⟩,
      Nat.succ_le_succ h.2.2.2⟩

theorem accP (hAA : A + A <= M) (b : List Nat) (hb : allB A b) (hbN : b.length <= N) : forall tl : List Nat, allB A tl ->
    P0 A M N (lrec (b, ([] : List Nat)) (fun x _ acc => rstep x acc) tl).1 (lrec (b, ([] : List Nat)) (fun x _ acc => rstep x acc) tl).2 tl.length
  | [], _ => ⟨hb, hbN, True.intro, Nat.le_refl 0⟩
  | x :: tl, h => by
    have ih := accP hAA b hb hbN tl h.2
    show P0 A M N (rstep x (lrec (b, ([] : List Nat)) (fun x _ acc => rstep x acc) tl)).1
      (rstep x (lrec (b, ([] : List Nat)) (fun x _ acc => rstep x acc) tl)).2 (tl.length + 1)
    exact rstepP A M N hAA x h.1 _ _ tl.length ih

/-- the code bound of a pair of value lists. -/
def cPP (M N : Nat) : Nat := cL M N + cL M N + 2 + cL M N

theorem codePP (bs o : List Nat) (hb : allB M bs) (hbN : bs.length <= N) (ho : allB M o) (hoN : o.length <= N) :
    (cV (vc (.prod (.list .nat) (.list .nat)) ((bs, o) : Ty.D (.prod (.list .nat) (.list .nat))))).length <= cPP M N := by
  show (enc (cV (vcL (vc .nat) bs)) (cV (vcL (vc .nat) o))).length <= _
  rw [enc_len]
  have h1 := codeL M N bs hb hbN
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h1) (Nat.le_refl 2)) (codeL M N o ho hoN)

theorem allB_addRS (hAA : A + A <= M) : forall a b : List Nat, allB A a -> allB A b -> allB M (addRS a b)
  | [], b, _, hb => allB_mono A M (Nat.le_trans (Nat.le_add_right A A) hAA) b hb
  | x :: a, [], ha, _ => allB_mono A M (Nat.le_trans (Nat.le_add_right A A) hAA) (x :: a) ha
  | _ :: a, _ :: b, ha, hb => ⟨Nat.le_trans (Nat.add_le_add ha.1 hb.1) hAA, allB_addRS hAA a b ha.2 hb.2⟩

theorem len_addRS : forall (n : Nat) (a b : List Nat), a.length <= n -> b.length <= n -> (addRS a b).length <= n
  | _, [], _, _, hb => hb
  | _, _ :: _, [], ha, _ => ha
  | 0, _ :: _, _ :: _, ha, _ => absurd ha (Nat.not_succ_le_zero _)
  | n + 1, _ :: a, _ :: b, ha, hb => Nat.succ_le_succ (len_addRS n a b (Nat.le_of_succ_le_succ ha) (Nat.le_of_succ_le_succ hb))

end

section
variable {G : List Ty}

abbrev SR : Ty := .prod (.list .nat) (.list .nat)

theorem acc_add (r : Env G) (b : List Nat) (tl : List Nat) :
    lrec ((b, ([] : List Nat)) : Ty.D SR) (fun a tl acc => den (G := SR :: .nat :: .list .nat :: G) stepRT
      (Env.cons acc (Env.cons a (Env.cons tl r)))) tl = lrec (b, ([] : List Nat)) (fun x _ acc => rstep x acc) tl :=
  lrec_congr (A := List Nat × List Nat) (B := Nat) (b, ([] : List Nat))
    (fun x tl acc => den (G := SR :: .nat :: .list .nat :: G) stepRT (Env.cons acc (Env.cons x (Env.cons tl r))))
    (fun x _ acc => rstep x acc) (stepRT_val r) tl

/-- **one ragged-sum step satisfies the value bound.** -/
theorem vb_stepRT (A M N W : Nat) (hM : 6 * M + 2 <= W) (hP : cPP M N <= W) (hAA : A + A <= M)
    (r : Env G) (x : Nat) (tl bs o : List Nat) (k : Nat) (hx : x <= A) (hs : P0 A M N bs o k) (hk : k + 1 <= N) :
    VB W stepRT (Env.cons (t := SR) ((bs, o) : Ty.D SR) (Env.cons (t := .nat) x (Env.cons (t := .list .nat) tl r))) := by
  have hAM : A <= M := Nat.le_trans (Nat.le_add_right A A) hAA
  have hL : cL M N <= W := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_trans (Nat.le_add_right _ _) hP))
  have hcl : forall u : List Nat, allB M u -> u.length <= N -> (cV (vc (.list .nat) u)).length <= W := fun u hu hn =>
    Nat.le_trans (codeL M N u hu hn) hL
  have hpp : forall u v : List Nat, allB M u -> u.length <= N -> allB M v -> v.length <= N ->
      (cV (vc SR ((u, v) : Ty.D SR))).length <= W := fun u v hu hun hv hvn => Nat.le_trans (codePP M N u v hu hun hv hvn) hP
  have hbM : allB M bs := allB_mono A M hAM bs hs.1
  have hoN : o.length <= N := Nat.le_trans hs.2.2.2 (Nat.le_trans (Nat.le_succ k) hk)
  have hS : (cV (vc SR ((bs, o) : Ty.D SR))).length <= W := hpp bs o hbM hs.2.1 hs.2.2.1 hoN
  have hxo : (cV (vc (.list .nat) (x :: o))).length <= W :=
    hcl (x :: o) ⟨Nat.le_trans hx hAM, hs.2.2.1⟩ (Nat.le_trans (Nat.succ_le_succ hs.2.2.2) hk)
  have hR := rstepP A M N hAA x hx bs o k hs
  refine ⟨?_, ⟨hcl bs hbM hs.2.1, hS⟩, ⟨?_, hcl [] True.intro (Nat.zero_le N), ⟨hxo, nb M W hM x (Nat.le_trans hx hAM),
    ⟨hcl o hs.2.2.1 hoN, hS⟩⟩⟩, fun y ys e => ?_⟩
  · refine Eq.mpr (congrArg (fun s : List Nat × List Nat => (cV (vc SR s)).length <= W) (stepRT_val r x tl (bs, o))) ?_
    exact hpp _ _ (allB_mono A M hAM _ hR.1) hR.2.1 hR.2.2.1 (Nat.le_trans hR.2.2.2 hk)
  · show (cV (vc SR ((([] : List Nat), x :: o) : Ty.D SR))).length <= W
    exact hpp [] (x :: o) True.intro (Nat.zero_le N) ⟨Nat.le_trans hx hAM, hs.2.2.1⟩ (Nat.le_trans (Nat.succ_le_succ hs.2.2.2) hk)
  · have hb' : allB A ((y : Nat) :: ys) := Eq.mpr (congrArg (allB A) e) hs.1
    have hbN' : ((y : Nat) :: ys).length <= N := Eq.mpr (congrArg (fun l : List Nat => l.length <= N) e) hs.2.1
    have ev : den (G := Ty.nat :: .list .nat :: SR :: .nat :: .list .nat :: G) (addT (.var (.s (.s (.s .z)))) (.var .z))
        (Env.cons (t := .nat) y (Env.cons (t := .list .nat) ys (Env.cons (t := SR) ((bs, o) : Ty.D SR) (Env.cons (t := .nat) x
          (Env.cons (t := .list .nat) tl r))))) = Nat.add x y := Found.Pnp2986.den_add _ _ _
    have hys : ys.length <= N := Nat.le_trans (Nat.le_succ _) hbN'
    have hsum : allB M (Nat.add x y :: o) := ⟨Nat.le_trans (Nat.add_le_add hx hb'.1) hAA, hs.2.2.1⟩
    have hsN : (Nat.add x y :: o).length <= N := Nat.le_trans (Nat.succ_le_succ hs.2.2.2) hk
    refine ⟨?_, hcl ys (allB_mono A M hAM ys hb'.2) hys, ⟨?_, vb_add M W hM _ _ _ (nb M W hM x (Nat.le_trans hx hAM))
      (nb M W hM y (Nat.le_trans hb'.1 hAM)) (Nat.le_trans (Nat.add_le_add hx hb'.1) hAA), ⟨hcl o hs.2.2.1 hoN, hS⟩⟩⟩
    · refine Eq.mpr (congrArg (fun v : Nat => (cV (vc SR ((ys, v :: o) : Ty.D SR))).length <= W) ev) ?_
      exact hpp ys _ (allB_mono A M hAM ys hb'.2) hys hsum hsN
    · refine Eq.mpr (congrArg (fun v : Nat => (cV (vc (.list .nat) (v :: o))).length <= W) ev) ?_
      exact hcl _ hsum hsN

/-- **the value bound of the ragged sum.** -/
theorem vb_addRT (A M N W : Nat) (hM : 6 * M + 2 <= W) (hP : cPP M N <= W) (hAA : A + A <= M)
    (a b : Tm G (.list .nat)) (r : Env G) (ha : VB W a r) (hb : VB W b r)
    (haB : allB A (den a r)) (haN : (den a r).length <= N) (hbB : allB A (den b r)) (hbN : (den b r).length <= N) :
    VB W (addRT a b) r := by
  have hAM : A <= M := Nat.le_trans (Nat.le_add_right A A) hAA
  have hL : cL M N <= W := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_trans (Nat.le_add_right _ _) hP))
  have hcl : forall u : List Nat, allB M u -> u.length <= N -> (cV (vc (.list .nat) u)).length <= W := fun u hu hn =>
    Nat.le_trans (codeL M N u hu hn) hL
  have hpp : forall u v : List Nat, allB M u -> u.length <= N -> allB M v -> v.length <= N ->
      (cV (vc SR ((u, v) : Ty.D SR))).length <= W := fun u v hu hun hv hvn => Nat.le_trans (codePP M N u v hu hun hv hvn) hP
  have hra : allB A (den (revT a) r) := Eq.mpr (congrArg (allB A) (den_rev a r)) (allB_revS A _ haB)
  have hrn : (den (revT a) r).length <= N := Eq.mpr (congrArg (fun l : List Nat => l.length <= N) (den_rev a r))
    (Nat.le_trans (Nat.le_of_eq (len_revS _)) haN)
  have hF := accP A M N hAA (den b r) hbB hbN (den (revT a) r) hra
  have eF : den (G := G) (.listrec (revT a) (.pair b .nil) stepRT) r =
      lrec (den b r, ([] : List Nat)) (fun x _ acc => rstep x acc) (den (revT a) r) := acc_add r (den b r) (den (revT a) r)
  have hFS : (cV (vc SR (den (G := G) (.listrec (revT a) (.pair b .nil) stepRT) r))).length <= W := by
    rw [eF]
    exact hpp _ _ (allB_mono A M hAM _ hF.1) hF.2.1 hF.2.2.1 (Nat.le_trans hF.2.2.2 hrn)
  have vL : VB W (G := G) (.listrec (revT a) (.pair b .nil) stepRT) r := by
    refine ⟨hFS, vb_rev W a r ha, ⟨hpp _ [] (allB_mono A M hAM _ hbB) hbN True.intro (Nat.zero_le N), hb,
      hcl [] True.intro (Nat.zero_le N)⟩, ?_⟩
    refine rec_inv _ (fun u => allB A u /\ u.length <= N) (fun x tl hq => ?_)
      (fun _ _ hq => ⟨hq.1.2, Nat.le_trans (Nat.le_succ _) hq.2⟩) (den (revT a) r) ⟨hra, hrn⟩
    have hs := accP A M N hAA (den b r) hbB hbN tl hq.1.2
    refine Eq.mpr (congrArg (fun s : List Nat × List Nat => VB W stepRT (Env.cons (t := SR) s (Env.cons (t := .nat) x
      (Env.cons (t := .list .nat) tl r)))) (acc_add r (den b r) tl)) ?_
    exact vb_stepRT A M N W hM hP hAA r x tl _ _ tl.length hq.1.1 hs hq.2
  have hFo : allB M (den (G := G) (.listrec (revT a) (.pair b .nil) stepRT) r).2 /\
      (den (G := G) (.listrec (revT a) (.pair b .nil) stepRT) r).2.length <= N := by
    rw [eF]
    exact ⟨hF.2.2.1, Nat.le_trans hF.2.2.2 hrn⟩
  have hFb : allB M (den (G := G) (.listrec (revT a) (.pair b .nil) stepRT) r).1 /\
      (den (G := G) (.listrec (revT a) (.pair b .nil) stepRT) r).1.length <= N := by
    rw [eF]
    exact ⟨allB_mono A M hAM _ hF.1, hF.2.1⟩
  have vS : VB W (G := G) (.snd (.listrec (revT a) (.pair b .nil) stepRT)) r := ⟨hcl _ hFo.1 hFo.2, vL⟩
  have vF : VB W (G := G) (.fst (.listrec (revT a) (.pair b .nil) stepRT)) r := ⟨hcl _ hFb.1 hFb.2, vL⟩
  have eA : List.append (den (revT (.snd (.listrec (revT a) (.pair b .nil) stepRT))) r)
      (den (G := G) (.fst (.listrec (revT a) (.pair b .nil) stepRT)) r) = addRS (den a r) (den b r) :=
    (den_app (revT (.snd (.listrec (revT a) (.pair b .nil) stepRT))) (.fst (.listrec (revT a) (.pair b .nil) stepRT)) r).symm.trans
      (den_addRT a b r)
  exact Found.Pnp3003.vb_app W _ _ r (vb_rev W _ r vS) vF
    (Eq.mpr (congrArg (fun l : List Nat => (cV (vcL (vc .nat) l)).length <= W) eA)
      (hcl _ (allB_addRS A M hAA _ _ haB hbB) (len_addRS N _ _ haN hbN)))

end

end Found.Pnp3179

#print axioms Found.Pnp3179.rstepP
#print axioms Found.Pnp3179.accP
#print axioms Found.Pnp3179.codePP
#print axioms Found.Pnp3179.allB_addRS
#print axioms Found.Pnp3179.len_addRS
#print axioms Found.Pnp3179.acc_add
#print axioms Found.Pnp3179.vb_stepRT
#print axioms Found.Pnp3179.vb_addRT
