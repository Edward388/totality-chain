/-
  T330 piece 3498. found/Pnp3498 -- chain 3, step c5d-12a: the value bound of the seed-product term prodT.
  prodT Vs (Pnp3311) folds the vectors from the right: the empty product is [[]] and a vector V puts each of its
  entries t in front of every earlier choice (bindL over V of mapL (t :: .)). Every value met in the fold is a part
  of the product of some suffix of Vs: an entry of V, an earlier product, a chunk mapL (t :: .) of the next product,
  or one of its rows t :: s. So prodT Vs stays below W when Vs does and the product of every suffix of Vs codes at
  most W (vb_prodT); one step of the fold is vb_stepP.
    * rowF, stepP, prodT_eq, suf_all, vb_stepP, vb_prodT.
  CIC dependence: none.
-/
import found.Pnp3311
import found.Pnp3155
import found.Pnp3479
import found.Pnp2996
namespace Found.Pnp3498
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2965 (cV)
open Found.Pnp3001 (VB vb_res)
open Found.Pnp3150 (mapGT bindGT den_mapGT)
open Found.Pnp3154 (code_tail vb_mapGT vb_bindGT)
open Found.Pnp3155 (code_nil_le code_mem code_bind_mem mem_bind mem_map)
open Found.Pnp3146 (map_congr bind_congr)
open Found.Pnp3310 (vTy)
open Found.Pnp3311 (tTy prodT)
open Found.Pnp3479 (Suf mem_suf)
open LibAccFqRounds (mapL bindL)

variable {G : List Ty}

/-- the fold step of prodT. -/
def stepP : Tm (.list (.list tTy) :: vTy :: .list vTy :: G) (.list (.list tTy)) :=
  bindGT (mapGT (.cons (.var (.s .z)) (.var .z)) (.var (.s .z))) (.var (.s .z))

/-- the rows that an entry t of a vector adds in front of the earlier product A. -/
def rowF (A : List (List (Ty.D tTy))) (t : Ty.D tTy) : List (List (Ty.D tTy)) := mapL (fun s : List (Ty.D tTy) => t :: s) A

theorem prodT_eq (Vs : Tm G (.list vTy)) : prodT Vs = .listrec Vs (.cons .nil .nil) stepP := rfl

/-- a property of every split x :: tl that is a suffix of L holds along the fold of L. -/
theorem suf_all {A : Type} (L0 : List A) (P : A -> List A -> Prop) :
    forall L : List A, Suf L L0 -> (forall x tl, Suf (x :: tl) L0 -> P x tl) -> lrec True (fun x tl q => q /\ P x tl) L
  | [], _, _ => True.intro
  | x :: tl, ⟨v, e⟩, h =>
    ⟨suf_all L0 P tl ⟨v ++ [x], (Found.Pnp2996.appG_assoc v [x] tl).trans e⟩ h, h x tl ⟨v, e⟩⟩

/-- **one fold step of prodT stays below W.** -/
theorem vb_stepP (W : Nat) (r : Env G) (A : Ty.D (.list (.list tTy))) (V : Ty.D vTy) (tl : Ty.D (.list vTy))
    (hV : (cV (vc vTy V)).length <= W) (hA : (cV (vc (.list (.list tTy)) A)).length <= W)
    (hB : (cV (vc (.list (.list tTy)) (bindL (rowF A) V))).length <= W) :
    VB W (stepP (G := G)) (.cons A (.cons V (.cons tl r))) := by
  have hn : (cV (vc (.list (.list tTy)) ([] : List (Ty.D (.list tTy))))).length <= W := Nat.le_trans (code_nil_le _ _) hB
  refine vb_bindGT W _ _ (.var (.s .z)) hV hn (fun t ht => ?_) ?_
  · refine vb_mapGT W _ _ (.var (.s .z)) hA hn (fun s hs => ?_) ?_
    · have hts : (cV (vc (.list tTy) (show Ty.D (.list tTy) from t :: s))).length <= W :=
        Nat.le_trans (code_mem _ (mem_bind (rowF A) (mem_map (fun s : List (Ty.D tTy) => t :: s) hs) ht)) hB
      exact ⟨hts, Nat.le_trans (Found.Pnp3131.le_enc (cV (vc tTy t)) (cV (vcL (vc tTy) s))) hts,
        Nat.le_trans (code_tail tTy t s) hts⟩
    · exact Nat.le_trans (code_bind_mem (.list tTy) (rowF A) (l := V) ht) hB
  · exact Nat.le_trans (Nat.le_of_eq (congrArg (fun l => (cV (vc (.list (.list tTy)) l)).length)
      (bind_congr _ (rowF A) (fun t => (den_mapGT _ _ _).trans (map_congr _ _ (fun _ => rfl) A)) V))) hB

/-- **the value bound of the seed-product term.** -/
theorem vb_prodT (W : Nat) (Vs : Tm G (.list vTy)) (r : Env G) (hV : VB W Vs r)
    (hP : forall l, Suf l (den Vs r) -> (cV (vc (.list (.list tTy)) (LibAccProdBad.prodL' l))).length <= W) :
    VB W (prodT Vs) r := by
  have hW := vb_res W Vs r hV
  have h0 : (cV (vc (.list (.list tTy)) ([[]] : List (Ty.D (.list tTy))))).length <= W :=
    hP [] ⟨den Vs r, Found.Pnp2996.appG_nil (den Vs r)⟩
  have hacc : forall tl : List (Ty.D vTy),
      lrec (den (G := G) (Tm.cons (Tm.nil (t := tTy)) Tm.nil) r)
        (fun a tl acc => den (stepP (G := G)) (.cons acc (.cons a (.cons tl r)))) tl = LibAccProdBad.prodL' tl := fun tl =>
    (Found.Pnp2987.lrec_congr _ _ (fun V _ acc => bindL (rowF acc) V)
      (fun V tl acc => (Found.Pnp3150.den_bindGT _ _ _).trans
        (bind_congr _ _ (fun t => (den_mapGT _ _ _).trans (map_congr _ _ (fun _ => rfl) acc)) V)) tl).trans
      (Found.Pnp3311.den_prodT.aux tl)
  rw [prodT_eq]
  refine ⟨?_, hV, ⟨h0, Nat.le_trans (code_mem _ (List.Mem.head [])) h0, Nat.le_trans (code_nil_le _ _) h0⟩,
    suf_all (den Vs r) _ (den Vs r) ⟨[], rfl⟩ (fun x tl hs => ?_)⟩
  · rw [← prodT_eq, Found.Pnp3311.den_prodT]
    exact hP (den Vs r) ⟨[], rfl⟩
  · rw [hacc tl]
    match hs with
    | ⟨v, e⟩ =>
      refine vb_stepP W r _ x tl ?_ ?_ ?_
      · exact Nat.le_trans (code_mem _ (e ▸ mem_suf x tl v)) hW
      · exact hP tl ⟨v ++ [x], (Found.Pnp2996.appG_assoc v [x] tl).trans e⟩
      · exact hP (x :: tl) ⟨v, e⟩

end Found.Pnp3498

#print axioms Found.Pnp3498.prodT_eq
#print axioms Found.Pnp3498.suf_all
#print axioms Found.Pnp3498.vb_stepP
#print axioms Found.Pnp3498.vb_prodT
