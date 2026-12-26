/-
  T330 piece 3006. found/Pnp3006 -- cell 3, step C3-7 (s3, TL6i): value bounds (VB) for zipT.
  If the entries of a are at most Ma, those of b at most Mb, Ma + Mb <= M, both lists have at most N entries, and
  W covers the code of a pair of such lists (cP M N <= W) and of a number at most M (6M + 2 <= W), then zipT a b satisfies
  VB W (vb_zip). Every state of the fold is bounded by zinv (Pnp3005), and the step is handled once for all states (stepVB).
    * TP, stepZ, zip_eq, cP, cL_le, pairB, lB, hsZ, stepVB, vb_zip.
  CIC dependence: none.
-/
import found.Pnp3005
namespace Found.Pnp3006
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2963 (V)
open Found.Pnp2986 (addT den_add)
open Found.Pnp2987 (lrec_congr)
open Found.Pnp2989 (revS revT den_rev)
open Found.Pnp2992 (zstep zipT)
open Found.Pnp2999 (nil_len)
open Found.Owf140 (enc_len)
open Found.Pnp3001 (VB)
open Found.Pnp3002 (nb vb_add)
open Found.Pnp3004 (rec_inv vb_rev)
open Found.Pnp3005 (allB cL codeL allB_mono allB_revS len_revS zinv)

abbrev TP : Ty := Ty.prod (Ty.list Ty.nat) (Ty.list Ty.nat)

/-- the step of the zip fold. -/
def stepZ {G : List Ty} : Tm (TP :: Ty.nat :: Ty.list Ty.nat :: G) TP :=
  .listcase (.fst (.var .z)) (.pair .nil (.snd (.var .z)))
    (.pair (.var (.s .z)) (.cons (addT (.var (.s (.s (.s .z)))) (.var .z)) (.snd (.var (.s (.s .z))))))

theorem zip_eq {G : List Ty} (a b : Tm G (.list .nat)) : zipT a b = revT (.snd (.listrec (revT a) (.pair b .nil) stepZ)) := rfl

/-- the code bound of a pair of bounded lists. -/
def cP (M N : Nat) : Nat := cL M N + cL M N + 2 + cL M N

theorem cL_le (M N : Nat) : cL M N <= cP M N := Nat.le_add_left _ _

theorem pairB (M N W : Nat) (hW : cP M N <= W) (p : List Nat × List Nat) (hu : allB M p.1) (hun : p.1.length <= N)
    (hv : allB M p.2) (hvn : p.2.length <= N) : (cV (vc TP p)).length <= W := by
  show (Found.Pnp4.enc (cV (vcL (vc .nat) p.1)) (cV (vcL (vc .nat) p.2))).length <= W
  rw [enc_len]
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (codeL M N _ hu hun) (codeL M N _ hu hun)) 2)
    (codeL M N _ hv hvn)) hW

theorem lB (M N W : Nat) (hW : cP M N <= W) (u : List Nat) (hu : allB M u) (hun : u.length <= N) :
    (cV (vcL (vc .nat) u)).length <= W := Nat.le_trans (codeL M N u hu hun) (Nat.le_trans (cL_le M N) hW)

theorem hsZ {G : List Ty} (x : Nat) (tl : List Nat) (acc : List Nat × List Nat) (r : Env G) :
    den (G := TP :: Ty.nat :: Ty.list Ty.nat :: G) stepZ (Env.cons acc (Env.cons x (Env.cons tl r))) = zstep x acc := by
  cases acc with
  | mk bs o =>
    cases bs with
    | nil => rfl
    | cons y ys =>
      show (ys, den (addT (G := Ty.nat :: Ty.list Ty.nat :: TP :: Ty.nat :: Ty.list Ty.nat :: G)
        (.var (.s (.s (.s .z)))) (.var .z)) _ :: o) = (ys, (x + y) :: o)
      rw [den_add]
      rfl

theorem stepVB {G : List Ty} (Ma Mb M N W : Nat) (hM : Ma + Mb <= M) (hMb : Mb <= M) (hW1 : cP M N <= W) (hW2 : 6 * M + 2 <= W)
    (x : Nat) (tl : List Nat) (acc : List Nat × List Nat) (r : Env G) (hx : x <= Ma) (h1 : allB Mb acc.1)
    (h1n : acc.1.length <= N) (h2 : allB M acc.2) (h2n : acc.2.length + 1 <= N) :
    VB W (stepZ (G := G)) (Env.cons (t := TP) acc (Env.cons (t := Ty.nat) x (Env.cons (t := Ty.list Ty.nat) tl r))) := by
  cases acc with
  | mk bs o =>
    have hbM : allB M bs := allB_mono Mb M hMb bs h1
    have hon : o.length <= N := Nat.le_trans (Nat.le_succ _) h2n
    have hacc : (cV (vc TP (bs, o))).length <= W := pairB M N W hW1 (bs, o) hbM h1n h2 hon
    have h2W : 2 <= W := Nat.le_trans (Nat.le_add_left 2 _) (Nat.le_trans (cL_le M N) hW1)
    cases bs with
    | nil =>
      exact ⟨pairB M N W hW1 ([], o) True.intro (Nat.zero_le _) h2 hon,
        ⟨Nat.le_trans (Nat.le_of_eq nil_len) h2W, hacc⟩,
        ⟨pairB M N W hW1 ([], o) True.intro (Nat.zero_le _) h2 hon, Nat.le_trans (Nat.le_of_eq nil_len) h2W,
          ⟨lB M N W hW1 o h2 hon, hacc⟩⟩,
        fun y ys hyy => by cases hyy⟩
    | cons y ys =>
      have hxy : Nat.le (Nat.add x y) M := Nat.le_trans (Nat.add_le_add hx h1.1) hM
      have hys : allB M ys := allB_mono Mb M hMb ys h1.2
      have hysn : ys.length <= N := Nat.le_trans (Nat.le_succ _) h1n
      have hS : VB W (G := Ty.nat :: Ty.list Ty.nat :: TP :: Ty.nat :: Ty.list Ty.nat :: G)
          (.pair (.var (.s .z)) (.cons (addT (.var (.s (.s (.s .z)))) (.var .z)) (.snd (.var (.s (.s .z))))))
          (Env.cons (t := Ty.nat) y (Env.cons (t := Ty.list Ty.nat) ys
            (Env.cons (t := TP) (y :: ys, o) (Env.cons (t := Ty.nat) x (Env.cons (t := Ty.list Ty.nat) tl r))))) := by
        have hd : Nat.le (den (addT (G := Ty.nat :: Ty.list Ty.nat :: TP :: Ty.nat :: Ty.list Ty.nat :: G)
            (.var (.s (.s (.s .z)))) (.var .z))
            (Env.cons (t := Ty.nat) y (Env.cons (t := Ty.list Ty.nat) ys
              (Env.cons (t := TP) (y :: ys, o) (Env.cons (t := Ty.nat) x (Env.cons (t := Ty.list Ty.nat) tl r)))))) M :=
          Eq.mpr (congrArg (fun z => Nat.le z M) (den_add _ _ _)) hxy
        refine ⟨?_, lB M N W hW1 ys hys hysn, ⟨?_, vb_add M W hW2 _ _ _ (nb M W hW2 x (Nat.le_trans hx (Nat.le_trans (Nat.le_add_right _ _) hM)))
          (nb M W hW2 y (Nat.le_trans h1.1 hMb)) hxy, ⟨lB M N W hW1 o h2 hon, hacc⟩⟩⟩
        · exact pairB M N W hW1 (ys, _ :: o) hys hysn ⟨hd, h2⟩ h2n
        · exact lB M N W hW1 (_ :: o) ⟨hd, h2⟩ h2n
      refine ⟨?_, ⟨lB M N W hW1 (y :: ys) hbM h1n, hacc⟩,
        ⟨pairB M N W hW1 ([], o) True.intro (Nat.zero_le _) h2 hon, Nat.le_trans (Nat.le_of_eq nil_len) h2W,
          ⟨lB M N W hW1 o h2 hon, hacc⟩⟩, fun y' ys' hyy => ?_⟩
      · have hR := Found.Pnp3001.vb_res W _ _ hS
        exact hR
      · cases hyy
        exact hS

/-- **zipT satisfies the value bound.** -/
theorem vb_zip {G : List Ty} (Ma Mb M N W : Nat) (hM : Ma + Mb <= M) (hMb : Mb <= M) (hW1 : cP M N <= W) (hW2 : 6 * M + 2 <= W)
    (a b : Tm G (.list .nat)) (r : Env G) (ha : VB W a r) (hb : VB W b r) (haB : allB Ma (den a r)) (hbB : allB Mb (den b r))
    (haN : (den a r).length <= N) (hbN : (den b r).length <= N) : VB W (zipT a b) r := by
  have e2 : den (G := G) (.listrec (revT a) (.pair b .nil) stepZ) r
      = lrec (den b r, ([] : List Nat)) (fun x _ acc => zstep x acc) (revS (den a r)) :=
    (lrec_congr (den b r, ([] : List Nat)) _ (fun x _ acc => zstep x acc) (fun x tl acc => hsZ x tl acc r) (den (revT a) r)).trans
      (congrArg (lrec (den b r, ([] : List Nat)) (fun x _ acc => zstep x acc)) (den_rev a r))
  have hz := zinv Ma Mb M hM (den b r) hbB (revS (den a r)) (allB_revS Ma _ haB)
  have hlen : (revS (den a r)).length <= N := Nat.le_trans (Nat.le_of_eq (len_revS _)) haN
  have hF1 : allB M (Prod.fst (den (G := G) (.listrec (revT a) (.pair b .nil) stepZ) r)) :=
    Eq.mpr (congrArg (fun p => allB M (Prod.fst p)) e2) (allB_mono Mb M hMb _ hz.1)
  have hF1n : (Prod.fst (den (G := G) (.listrec (revT a) (.pair b .nil) stepZ) r)).length <= N :=
    Eq.mpr (congrArg (fun p => (Prod.fst p).length <= N) e2) (Nat.le_trans hz.2.1 hbN)
  have hF2 : allB M (Prod.snd (den (G := G) (.listrec (revT a) (.pair b .nil) stepZ) r)) :=
    Eq.mpr (congrArg (fun p => allB M (Prod.snd p)) e2) hz.2.2.1
  have hF2n : (Prod.snd (den (G := G) (.listrec (revT a) (.pair b .nil) stepZ) r)).length <= N :=
    Eq.mpr (congrArg (fun p => (Prod.snd p).length <= N) e2) (Nat.le_trans hz.2.2.2 hlen)
  have h2W : 2 <= W := Nat.le_trans (Nat.le_add_left 2 _) (Nat.le_trans (cL_le M N) hW1)
  show VB W (revT (.snd (.listrec (revT a) (.pair b .nil) stepZ))) r
  refine vb_rev W _ r ⟨lB M N W hW1 _ hF2 hF2n, pairB M N W hW1 _ hF1 hF1n hF2 hF2n, vb_rev W a r ha,
    ⟨pairB M N W hW1 (den b r, []) (allB_mono Mb M hMb _ hbB) hbN True.intro (Nat.zero_le _), hb,
      Nat.le_trans (Nat.le_of_eq nil_len) h2W⟩, ?_⟩
  refine rec_inv _ (fun u => allB Ma u /\ u.length <= N) (fun x tl hq => ?_)
    (fun x tl hq => ⟨hq.1.2, Nat.le_trans (Nat.le_succ _) hq.2⟩) _ ?_
  · have etl := lrec_congr (den b r, ([] : List Nat)) _ (fun x _ acc => zstep x acc) (fun x tl acc => hsZ x tl acc r) tl
    have zt := zinv Ma Mb M hM (den b r) hbB tl hq.1.2
    exact stepVB Ma Mb M N W hM hMb hW1 hW2 x tl _ r hq.1.1
      (Eq.mpr (congrArg (fun p => allB Mb (Prod.fst p)) etl) zt.1)
      (Eq.mpr (congrArg (fun p => (Prod.fst p).length <= N) etl) (Nat.le_trans zt.2.1 hbN))
      (Eq.mpr (congrArg (fun p => allB M (Prod.snd p)) etl) zt.2.2.1)
      (Eq.mpr (congrArg (fun p => (Prod.snd p).length + 1 <= N) etl) (Nat.le_trans (Nat.succ_le_succ zt.2.2.2) hq.2))
  · exact Eq.mpr (congrArg (fun u => allB Ma u /\ u.length <= N) (den_rev a r)) ⟨allB_revS Ma _ haB, hlen⟩

end Found.Pnp3006

#print axioms Found.Pnp3006.zip_eq
#print axioms Found.Pnp3006.cL_le
#print axioms Found.Pnp3006.pairB
#print axioms Found.Pnp3006.lB
#print axioms Found.Pnp3006.hsZ
#print axioms Found.Pnp3006.stepVB
#print axioms Found.Pnp3006.vb_zip
