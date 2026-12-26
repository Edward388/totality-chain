/-
  T330 piece 3161. found/Pnp3161 -- chain 3, step C3-7 s4 (TLA9f-16r, route R2): the value bound of the entrywise mod-p
  term. Remainders by p lie below p (allB_mapMod). A pair (list, number) of a list of at most N entries at most M and a
  number at most M codes in at most 2 cL M N + 2 + (6M+2) bits (prodLN). The fold of mapMT keeps the state
  (mapMod p tl, p) (st_mapMT), so when 0 < p < M, the list has at most N entries at most M, 3(6M+2)+2 <= V and
  2 cL M N + 2 + (6M+2) <= V, every value met by mapMT codes in at most V bits (vb_mapMT).
    * e4, allB_mapMod, prodLN, st_mapMT, stepVB_M, vb_mapMT.
  CIC dependence: none.
-/
import found.Pnp3159
import found.Pnp3055
import found.Pnp3004
import found.Pnp3005
namespace Found.Pnp3161
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Owf140 (enc_len)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2999 (cvN_le)
open Found.Pnp3001 (VB)
open Found.Pnp3002 (nb)
open Found.Pnp3004 (rec_inv)
open Found.Pnp3005 (allB cL codeL)
open Found.Pnp3053 (modT cnt cnt_inv)
open Found.Pnp3055 (mapMT mapMod len_mapMod lrec_mapMod lrec_congr den_modC GL)
open Found.Pnp3159 (le3 vb_modT)

theorem allB_mapMod (M P : Nat) (hP0 : 0 < P) (hP : P <= M) : forall l : List Nat, allB M (mapMod P l)
  | [] => True.intro
  | x :: l => ⟨Nat.le_trans (Nat.le_of_lt (cnt_inv P hP0 x).1) hP, allB_mapMod M P hP0 hP l⟩

/-- a (list, number) pair codes in at most 2 cL M N + 2 + (6M+2) bits. -/
theorem prodLN (M N : Nat) (l : List Nat) (P : Nat) (hl : allB M l) (hn : l.length <= N) (hP : P <= M) :
    (cV (vc (.prod (.list .nat) .nat) ((l, P) : Ty.D (.prod (.list .nat) .nat)))).length <= cL M N + cL M N + 2 + (6 * M + 2) := by
  show (enc (cV (vcL (vc .nat) l)) (cV (vcN P))).length <= _
  rw [enc_len]
  have h1 := codeL M N l hl hn
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h1) (Nat.le_refl 2)) (cvN_le P M hP)

section
variable {G : List Ty}

theorem st_mapMT (p : Tm G .nat) (r : Env G) (tl : List Nat) :
    lrec (den (G := G) (.pair .nil p) r) (fun a tl acc => den (G := GL G)
      (.pair (.cons (modT (G := GL G) (.var (.s .z)) (.snd (.var .z))) (.fst (.var .z))) (.snd (.var .z)))
      (.cons (t := .prod (.list .nat) .nat) acc (.cons (t := .nat) a (.cons (t := .list .nat) tl r)))) tl = (mapMod (den p r) tl, den p r) :=
  (lrec_congr (A := List Nat × Nat) (B := Nat) ((([] : List Nat), den p r)) _
    (fun a _ s => (cnt s.2 a :: s.1, s.2))
    (fun a tl s => congrArg (fun x : Nat => (x :: s.1, s.2))
      (den_modC (G := GL G) (.var (.s .z)) (.snd (.var .z))
        (.cons (t := .prod (.list .nat) .nat) s (.cons (t := .nat) a (.cons (t := .list .nat) tl r)))))
    tl).trans (lrec_mapMod (den p r) tl)

theorem stepVB_M (M N V : Nat) (h8 : 8 <= V) (h3 : 3 * (6 * M + 2) + 2 <= V)
    (hW : cL M N + cL M N + 2 + (6 * M + 2) <= V) (r : Env G) (A : List Nat) (P x : Nat) (tl : List Nat)
    (hA : allB M A) (hAl : A.length + 1 <= N) (hx : x <= M) (hP0 : 0 < P) (hP1 : Nat.lt P M) :
    VB V (G := GL G) (.pair (.cons (modT (G := GL G) (.var (.s .z)) (.snd (.var .z))) (.fst (.var .z))) (.snd (.var .z)))
      (.cons (t := .prod (.list .nat) .nat) ((A, P) : Ty.D (.prod (.list .nat) .nat)) (.cons (t := .nat) x (.cons (t := .list .nat) tl r))) := by
  have hM : 6 * M + 2 <= V := le3 (6 * M + 2) V h3
  have hP : P <= M := Nat.le_of_lt hP1
  have hAn : A.length <= N := Nat.le_trans (Nat.le_succ _) hAl
  have hc : cnt P x <= M := Nat.le_trans (Nat.le_of_lt (cnt_inv P hP0 x).1) hP
  have hcl : allB M (cnt P x :: A) := ⟨hc, hA⟩
  have hL : forall l : List Nat, allB M l -> l.length <= N -> (cV (vcL (vc .nat) l)).length <= V := fun l hl hn =>
    Nat.le_trans (codeL M N l hl hn) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans (Nat.le_add_right _ _) hW)))
  have hv : VB V (G := GL G) (.var .z)
      (.cons (t := .prod (.list .nat) .nat) ((A, P) : Ty.D (.prod (.list .nat) .nat)) (.cons (t := .nat) x (.cons (t := .list .nat) tl r))) :=
    Nat.le_trans (prodLN M N A P hA hAn hP) hW
  have hsnd : VB V (G := GL G) (.snd (.var .z))
      (.cons (t := .prod (.list .nat) .nat) ((A, P) : Ty.D (.prod (.list .nat) .nat)) (.cons (t := .nat) x (.cons (t := .list .nat) tl r))) :=
    ⟨nb M V hM P hP, hv⟩
  have hmod := vb_modT M V h8 h3 (G := GL G) (.var (.s .z)) (.snd (.var .z))
    (.cons (t := .prod (.list .nat) .nat) ((A, P) : Ty.D (.prod (.list .nat) .nat)) (.cons (t := .nat) x (.cons (t := .list .nat) tl r)))
    (nb M V hM x hx) hsnd hP0 hP1
  have e := den_modC (G := GL G) (.var (.s .z)) (.snd (.var .z))
    (.cons (t := .prod (.list .nat) .nat) ((A, P) : Ty.D (.prod (.list .nat) .nat)) (.cons (t := .nat) x (.cons (t := .list .nat) tl r)))
  refine ⟨?_, ⟨?_, hmod, ⟨hL A hA hAn, hv⟩⟩, hsnd⟩
  · exact Eq.mpr (congrArg (fun c : Nat => (cV (vc (.prod (.list .nat) .nat) ((c :: A, P) : Ty.D (.prod (.list .nat) .nat)))).length <= V) e)
      (Nat.le_trans (prodLN M N (cnt P x :: A) P hcl hAl hP) hW)
  · exact Eq.mpr (congrArg (fun c : Nat => (cV (vcL (vc .nat) (c :: A))).length <= V) e) (hL _ hcl hAl)

/-- **the value bound of the entrywise mod-p term.** -/
theorem vb_mapMT (M N V : Nat) (h8 : 8 <= V) (h3 : 3 * (6 * M + 2) + 2 <= V)
    (hW : cL M N + cL M N + 2 + (6 * M + 2) <= V) (l : Tm G (.list .nat)) (p : Tm G .nat) (r : Env G)
    (hl : VB V l r) (hp : VB V p r) (hP0 : Nat.lt 0 (den p r)) (hP1 : Nat.lt (den p r) M)
    (hlB : allB M (den l r)) (hlN : (den l r).length <= N) :
    VB V (mapMT l p) r := by
  have hM : 6 * M + 2 <= V := le3 (6 * M + 2) V h3
  have hP : Nat.le (den p r) M := Nat.le_of_lt hP1
  have hst := st_mapMT p r (den l r)
  have hB := allB_mapMod M (den p r) hP0 hP (den l r)
  have hN : (mapMod (den p r) (den l r)).length <= N := Nat.le_trans (Nat.le_of_eq (len_mapMod _ _)) hlN
  have hres : (cV (vc (.prod (.list .nat) .nat) ((mapMod (den p r) (den l r), den p r) : Ty.D (.prod (.list .nat) .nat)))).length <= V :=
    Nat.le_trans (prodLN M N _ _ hB hN hP) hW
  have hnil : (cV (vc (.prod (.list .nat) .nat) ((([] : List Nat), den p r) : Ty.D (.prod (.list .nat) .nat)))).length <= V :=
    Nat.le_trans (prodLN M N [] _ True.intro (Nat.zero_le N) hP) hW
  refine ⟨?_, ⟨?_, hl, ⟨hnil, Nat.le_trans (codeL M N [] True.intro (Nat.zero_le N)) (Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hW))), hp⟩, ?_⟩⟩
  · exact Eq.mpr (congrArg (fun s : List Nat × Nat => (cV (vcL (vc .nat) s.1)).length <= V) hst)
      (Nat.le_trans (codeL M N _ hB hN) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) hW))))
  · exact Eq.mpr (congrArg (fun s : List Nat × Nat => (cV (vc (.prod (.list .nat) .nat) s)).length <= V) hst) hres
  · refine rec_inv _ (fun u => allB M u /\ u.length <= N) (fun x tl hq => ?_) (fun _ _ hq => ⟨hq.1.2, Nat.le_trans (Nat.le_succ _) hq.2⟩)
      (den l r) ⟨hlB, hlN⟩
    rw [st_mapMT p r tl]
    exact stepVB_M M N V h8 h3 hW r _ _ x tl (allB_mapMod M _ hP0 hP tl)
      (Nat.le_trans (Nat.le_of_eq (congrArg Nat.succ (len_mapMod _ tl))) hq.2) hq.1.1 hP0 hP1

end

end Found.Pnp3161

#print axioms Found.Pnp3161.allB_mapMod
#print axioms Found.Pnp3161.prodLN
#print axioms Found.Pnp3161.st_mapMT
#print axioms Found.Pnp3161.stepVB_M
#print axioms Found.Pnp3161.vb_mapMT
