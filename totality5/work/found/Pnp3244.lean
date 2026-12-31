/-
  T330 piece 3244. found/Pnp3244 -- chain 3, step C3-7 s4 (TLA9f-18s-3): value bounds for one step stepN of the
  no-divisor test and for noDivT (Pnp3126). The state (ok, (h, p)) codes in at most cSN M N bits (codeSN). For p = q + 1
  with q + q q <= M and q + 1 < M, h with entries <= q and length <= N, and a candidate mb with entries <= q and
  1 <= |mb|, |mb| + 1 <= N, every value of stepN is bounded (vb_stepN, from vb_remT Pnp3172, vb_ngT Pnp3242, vb_allZT
  Pnp3243); over a list of such candidates noDivT has bounded values (vb_noDivT).
    * cSN, codeSN, mem_allB, CandOK, ne_of, vb_stepN, st_nd, vb_noDivT.
  CIC dependence: none.
-/
import found.Pnp3243
import found.Pnp3172
namespace Found.Pnp3244
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Owf140 (enc_len)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2989 (lenT den_len)
open Found.Pnp2999 (cvN_le cvB_le)
open Found.Pnp3001 (VB)
open Found.Pnp3004 (rec_inv)
open Found.Pnp3005 (allB cL codeL allB_mono)
open Found.Pnp3006 (cP)
open Found.Pnp3055 (mapMd)
open Found.Pnp3057 (mulL len_mulL)
open Found.Pnp3118 (noDivN)
open Found.Pnp3124 (remT den_remT)
open Found.Pnp3126 (allZT NE SN GN ngT den_ngT stepN noDivT nd_run)
open Found.Pnp3159 (le3)
open Found.Pnp3161 (prodLN)
open Found.Pnp3169 (allB_remF allB_mapMd len_mapMd)
open Found.Pnp3171 (cS)
open Found.Pnp3243 (bB vb_allZT)

variable {G : List Ty}

def cSN (M N : Nat) : Nat := 8 + 8 + 2 + (cL M N + cL M N + 2 + (6 * M + 2))

theorem codeSN (M N : Nat) (b : Bool) (l : List Nat) (P : Nat) (hl : allB M l) (hn : l.length <= N) (hP : P <= M) :
    (cV (vc SN ((b, (l, P)) : Ty.D SN))).length <= cSN M N := by
  show (enc (cV (vcB b)) (cV (vc (.prod (.list .nat) .nat) ((l, P) : Ty.D (.prod (.list .nat) .nat))))).length <= _
  rw [enc_len]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (cvB_le b) (cvB_le b)) (Nat.le_refl 2)) (prodLN M N l P hl hn hP)

theorem mem_allB (M x : Nat) : forall l : List Nat, allB M l -> List.Mem x l -> x <= M
  | _ :: _, h, List.Mem.head _ => h.1
  | _ :: _, h, List.Mem.tail _ hm => mem_allB M x _ h.2 hm

/-- every candidate has entries <= q, is nonempty and has length + 1 <= N. -/
def CandOK (q N : Nat) : List (List Nat) -> Prop
  | [] => True
  | mb :: M => (allB q mb /\ 1 <= mb.length /\ mb.length + 1 <= N) /\ CandOK q N M

theorem ne_of (q N : Nat) : forall M : List (List Nat), CandOK q N M -> NE M
  | [], _ => True.intro
  | _ :: M, h => ⟨h.1.2.1, ne_of q N M h.2⟩

/-- **one step of the no-divisor test has bounded values.** -/
theorem vb_stepN (q M N V : Nat) (h8 : 8 <= V) (h3 : 3 * (6 * M + 2) + 2 <= V)
    (hW : cL M N + cL M N + 2 + (6 * M + 2) <= V) (hP : cP M N <= V) (hS : cS M N <= V) (hSN : cSN M N <= V)
    (hAA : q + q * q <= M) (hA2 : q + q <= M) (hA1 : Nat.lt (q + 1) M) (hNV : 6 * N + 2 <= V)
    (r : Env G) (b : Bool) (h : List Nat) (mb : List Nat) (tl : List (List Nat))
    (hB : allB q h) (hN : h.length <= N) (hmb : allB q mb) (h1 : 1 <= mb.length) (hmN : mb.length + 1 <= N) :
    VB V (G := GN G) stepN (.cons (t := SN) ((b, (h, q + 1)) : Ty.D SN) (.cons (t := .list .nat) mb (.cons (t := .list (.list .nat)) tl r))) := by
  have hM : 6 * M + 2 <= V := le3 (6 * M + 2) V h3
  have hqM : q <= M := Nat.le_trans (Nat.le_succ q) (Nat.le_of_lt hA1)
  have hq1M : q + 1 <= M := Nat.le_of_lt hA1
  have hcL : cL M N <= V := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_trans (Nat.le_add_right _ _) hW))
  have hhM : allB M h := allB_mono q M hqM h hB
  have hmbM : allB M mb := allB_mono q M hqM mb hmb
  have hmN' : mb.length <= N := Nat.le_trans (Nat.le_succ _) hmN
  have hsv : (cV (vc SN ((b, (h, q + 1)) : Ty.D SN))).length <= V := Nat.le_trans (codeSN M N b h (q + 1) hhM hN hq1M) hSN
  have hvz : VB V (G := GN G) (.var .z) (.cons (t := SN) ((b, (h, q + 1)) : Ty.D SN) (.cons (t := .list .nat) mb (.cons (t := .list (.list .nat)) tl r))) := hsv
  have hpr : (cV (vc (.prod (.list .nat) .nat) ((h, q + 1) : Ty.D (.prod (.list .nat) .nat)))).length <= V :=
    Nat.le_trans (prodLN M N h (q + 1) hhM hN hq1M) hW
  have hsn : VB V (G := GN G) (.snd (.var .z)) (.cons (t := SN) ((b, (h, q + 1)) : Ty.D SN) (.cons (t := .list .nat) mb (.cons (t := .list (.list .nat)) tl r))) :=
    ⟨hpr, hvz⟩
  have hpv : VB V (G := GN G) (.snd (.snd (.var .z))) (.cons (t := SN) ((b, (h, q + 1)) : Ty.D SN) (.cons (t := .list .nat) mb (.cons (t := .list (.list .nat)) tl r))) :=
    ⟨Nat.le_trans (cvN_le (q + 1) M hq1M) hM, hsn⟩
  have hlv : VB V (G := GN G) (.fst (.snd (.var .z))) (.cons (t := SN) ((b, (h, q + 1)) : Ty.D SN) (.cons (t := .list .nat) mb (.cons (t := .list (.list .nat)) tl r))) :=
    ⟨Nat.le_trans (codeL M N h hhM hN) hcL, hsn⟩
  have hmv : VB V (G := GN G) (.var (.s .z)) (.cons (t := SN) ((b, (h, q + 1)) : Ty.D SN) (.cons (t := .list .nat) mb (.cons (t := .list (.list .nat)) tl r))) :=
    Nat.le_trans (codeL M N mb hmbM hmN') hcL
  have hxc : forall x, List.Mem x mb -> Nat.mul x q <= M := fun x hx =>
    Nat.le_trans (Nat.mul_le_mul_right q (mem_allB q x mb hmb hx)) (Nat.le_trans (Nat.le_add_left _ _) hAA)
  have hng := Found.Pnp3242.vb_ngT M N V h8 h3 hW (G := GN G) (.var (.s .z)) (.snd (.snd (.var .z)))
    (.cons (t := SN) ((b, (h, q + 1)) : Ty.D SN) (.cons (t := .list .nat) mb (.cons (t := .list (.list .nat)) tl r))) q
    hmv hpv rfl hA1 hmbM hmN' hxc (Found.Pnp3163.allB_mulL M q mb hxc) (Nat.le_trans (Nat.le_of_eq (len_mulL q mb)) hmN')
  have hgv : den (G := GN G) (ngT (.var (.s .z)) (.snd (.snd (.var .z))))
      (.cons (t := SN) ((b, (h, q + 1)) : Ty.D SN) (.cons (t := .list .nat) mb (.cons (t := .list (.list .nat)) tl r))) =
      mapMd (q + 1) (mulL q mb) := den_ngT _ _ _ q rfl
  have hdv := Found.Pnp3003.vb_len (W := V) (G := GN G) (.var (.s .z))
    (.cons (t := SN) ((b, (h, q + 1)) : Ty.D SN) (.cons (t := .list .nat) mb (.cons (t := .list (.list .nat)) tl r))) hmv
    (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 6 hmN') 2) hNV)
  have hrem := Found.Pnp3172.vb_remT q M N V mb.length h8 h3 hW hP hS hAA hA2 hA1 h1 hmN
    (G := GN G) (.fst (.snd (.var .z))) (ngT (.var (.s .z)) (.snd (.snd (.var .z)))) (.snd (.snd (.var .z))) (lenT (.var (.s .z)))
    (.cons (t := SN) ((b, (h, q + 1)) : Ty.D SN) (.cons (t := .list .nat) mb (.cons (t := .list (.list .nat)) tl r)))
    hlv hng hpv hdv rfl (den_len _ _) hB hN (by rw [hgv]; exact allB_mapMd q _)
    (Eq.mpr (congrArg (fun l : List Nat => l.length <= N) hgv)
      (Nat.le_trans (Nat.le_of_eq ((len_mapMd (q + 1) (mulL q mb)).trans (len_mulL q mb))) hmN'))
  have hall : allB M (den (G := GN G) (remT (.fst (.snd (.var .z))) (ngT (.var (.s .z)) (.snd (.snd (.var .z)))) (.snd (.snd (.var .z))) (lenT (.var (.s .z))))
      (.cons (t := SN) ((b, (h, q + 1)) : Ty.D SN) (.cons (t := .list .nat) mb (.cons (t := .list (.list .nat)) tl r)))) := by
    rw [den_remT q _ _ _ _ _ rfl]
    exact allB_mono q M hqM _ (allB_remF q _ _ _)
  exact ⟨Nat.le_trans (codeSN M N _ h (q + 1) hhM hN hq1M) hSN,
    ⟨bB V h8 _, vb_allZT M V h8 hM _ _ hrem hall, bB V h8 _, bB V h8 _, hvz⟩, hsn⟩

/-- the state of the no-divisor scan after a tail. -/
theorem st_nd (q : Nat) (h : Tm G (.list .nat)) (p : Tm G .nat) (r : Env G) (hp : den p r = q + 1) (tl : List (List Nat))
    (hne : NE tl) :
    lrec (den (G := G) (.pair .tt (.pair h p)) r) (fun mb tl s => den (G := GN G) stepN
      (.cons (t := SN) s (.cons (t := .list .nat) mb (.cons (t := .list (.list .nat)) tl r)))) tl =
      ((noDivN q (den h r) tl, (den h r, q + 1)) : Ty.D SN) := by
  show lrec ((true, (den h r, den p r)) : Ty.D SN) _ tl = _
  rw [hp]
  exact nd_run r q (den h r) tl hne

/-- **the no-divisor test has bounded values.** -/
theorem vb_noDivT (q M N V : Nat) (h8 : 8 <= V) (h3 : 3 * (6 * M + 2) + 2 <= V)
    (hW : cL M N + cL M N + 2 + (6 * M + 2) <= V) (hP : cP M N <= V) (hS : cS M N <= V) (hSN : cSN M N <= V)
    (hAA : q + q * q <= M) (hA2 : q + q <= M) (hA1 : Nat.lt (q + 1) M) (hNV : 6 * N + 2 <= V)
    (h : Tm G (.list .nat)) (Ms : Tm G (.list (.list .nat))) (p : Tm G .nat) (r : Env G)
    (hh : VB V h r) (hMs : VB V Ms r) (hpv : VB V p r) (hp : den p r = q + 1)
    (hB : allB q (den h r)) (hN : (den h r).length <= N) (hC : CandOK q N (den Ms r)) :
    VB V (noDivT h Ms p) r := by
  have hqM : q <= M := Nat.le_trans (Nat.le_succ q) (Nat.le_of_lt hA1)
  have hq1M : q + 1 <= M := Nat.le_of_lt hA1
  have hhM : allB M (den h r) := allB_mono q M hqM _ hB
  have hst := st_nd q h p r hp (den Ms r) (ne_of q N _ hC)
  have hres : (cV (vc SN ((noDivN q (den h r) (den Ms r), (den h r, q + 1)) : Ty.D SN))).length <= V :=
    Nat.le_trans (codeSN M N _ _ _ hhM hN hq1M) hSN
  refine ⟨bB V h8 _, ⟨Eq.mpr (congrArg (fun s : Ty.D SN => (cV (vc SN s)).length <= V) hst) hres, hMs,
    ⟨?_, bB V h8 _, ⟨?_, hh, hpv⟩⟩, ?_⟩⟩
  · show (cV (vc SN ((true, (den h r, den p r)) : Ty.D SN))).length <= V
    rw [hp]
    exact Nat.le_trans (codeSN M N _ _ _ hhM hN hq1M) hSN
  · show (cV (vc (.prod (.list .nat) .nat) ((den h r, den p r) : Ty.D (.prod (.list .nat) .nat)))).length <= V
    rw [hp]
    exact Nat.le_trans (prodLN M N _ _ hhM hN hq1M) hW
  · refine rec_inv _ (fun u => CandOK q N u) (fun x tl hq => ?_) (fun _ _ hq => hq.2) (den Ms r) hC
    rw [st_nd q h p r hp tl (ne_of q N tl hq.2)]
    exact vb_stepN q M N V h8 h3 hW hP hS hSN hAA hA2 hA1 hNV r _ (den h r) x tl hB hN hq.1.1 hq.1.2.1 hq.1.2.2

end Found.Pnp3244

#print axioms Found.Pnp3244.codeSN
#print axioms Found.Pnp3244.mem_allB
#print axioms Found.Pnp3244.ne_of
#print axioms Found.Pnp3244.vb_stepN
#print axioms Found.Pnp3244.st_nd
#print axioms Found.Pnp3244.vb_noDivT
