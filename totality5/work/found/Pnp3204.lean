/-
  T330 piece 3204. found/Pnp3204 -- chain 3, step C3-7 s4 (TLA9f-18l, route R2): membership, length and code bounds for
  the pair and tuple lists. An entry of an append, a bind or a map comes from one of its parts (mem_appI, mem_bindI,
  mem_mapI). A pair of prodL X Y has its parts in X and Y (mem_prodI), and a tuple of tupL P j has length j with all
  entries in P (mem_tupI). prodL X Y has |X| * |Y| entries and tupL P j has |P|^j (len_prodL, len_tupL). With the
  membership bound of a list code (vcL_le of Pnp3090) this gives explicit code bounds: a pair of bounded vectors codes at
  most cPr, a tuple of length at most T at most cTu, and the tuple list at most cTL (code_pr, code_tu, code_tupL).
    * mem_appI, mem_bindI, mem_mapI, mem_prodI, mem_tupI, len_bindC, len_prodL, len_tupL, cPr, cTu, cTL, code_pr,
      code_list, code_tu, code_tupL.
  CIC dependence: none.
-/
import found.Pnp3203
import found.Pnp3155
import found.Pnp3090
namespace Found.Pnp3204
set_option autoImplicit false
open Found.Owf140 (enc_len)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3005 (allB cL codeL)
open Found.Pnp3202 (pow_mono)
open LibAccFqRounds (mapL bindL tupL prodL)

theorem mem_appI {A : Type} {x : A} (b : List A) : forall a : List A, List.Mem x (List.append a b) -> List.Mem x a \/ List.Mem x b
  | [], h => Or.inr h
  | _ :: _, .head _ => Or.inl (.head _)
  | _ :: a, .tail _ h => (mem_appI b a h).elim (fun h' => Or.inl (.tail _ h')) Or.inr

theorem mem_bindI {A B : Type} (f : A -> List B) {y : B} : forall l : List A, List.Mem y (bindL f l) ->
    Exists (fun x => List.Mem x l /\ List.Mem y (f x))
  | [], h => nomatch h
  | x :: l, h => (mem_appI (bindL f l) (f x) h).elim (fun h1 => ⟨x, .head _, h1⟩)
      (fun h2 => (mem_bindI f l h2).elim (fun z hz => ⟨z, .tail _ hz.1, hz.2⟩))

theorem mem_mapI {A B : Type} (f : A -> B) {y : B} : forall l : List A, List.Mem y (mapL f l) ->
    Exists (fun x => List.Mem x l /\ y = f x)
  | [], h => nomatch h
  | x :: _, .head _ => ⟨x, .head _, rfl⟩
  | _ :: l, .tail _ h => (mem_mapI f l h).elim (fun z hz => ⟨z, .tail _ hz.1, hz.2⟩)

theorem mem_prodI {A B : Type} (X : List A) (Y : List B) (z : A × B) (h : List.Mem z (prodL X Y)) :
    List.Mem z.1 X /\ List.Mem z.2 Y :=
  (mem_bindI (fun x => mapL (fun y => (x, y)) Y) X h).elim (fun x hx =>
    (mem_mapI (fun y => (x, y)) Y hx.2).elim (fun y hy => by
      cases hy.2
      exact ⟨hx.1, hy.1⟩))

/-- every entry of a list is in P. -/
def InAll {A : Type} (P : List A) (τ : List A) : Prop := forall z, List.Mem z τ -> List.Mem z P

theorem mem_tupI {A : Type} (P : List A) : forall (j : Nat) (τ : List A), List.Mem τ (tupL P j) ->
    τ.length = j /\ InAll P τ
  | 0, τ, h => by
    cases h with
    | head _ => exact ⟨rfl, fun _ hz => nomatch hz⟩
    | tail _ h' => exact nomatch h'
  | j + 1, τ, h =>
    (mem_bindI (fun a => mapL (fun τ => a :: τ) (tupL P j)) P h).elim (fun a ha =>
      (mem_mapI (fun τ => a :: τ) (tupL P j) ha.2).elim (fun σ hσ => by
        cases hσ.2
        have ih := mem_tupI P j σ hσ.1
        refine ⟨congrArg Nat.succ ih.1, fun z hz => ?_⟩
        cases hz with
        | head _ => exact ha.1
        | tail _ hz' => exact ih.2 z hz'))

theorem len_mapL2 {A B : Type} (f : A -> B) : forall l : List A, (mapL f l).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_mapL2 f l)

theorem len_bindC {A B : Type} (f : A -> List B) (c : Nat) (hf : forall a, (f a).length = c) :
    forall l : List A, (bindL f l).length = l.length * c
  | [] => (Nat.zero_mul _).symm
  | a :: l => ((Found.Pnp3007.len_app' (f a) (bindL f l)).trans ((congrArg (fun k => k + (bindL f l).length) (hf a)).trans
      ((congrArg (fun k => c + k) (len_bindC f c hf l)).trans (Nat.add_comm _ _)))).trans (Nat.succ_mul _ _).symm

theorem len_prodL {A B : Type} (X : List A) (Y : List B) : (prodL X Y).length = X.length * Y.length :=
  len_bindC (fun x => mapL (fun y => (x, y)) Y) Y.length (fun _ => len_mapL2 _ Y) X

theorem len_tupL {A : Type} (P : List A) : forall j : Nat, (tupL P j).length = Nat.pow P.length j
  | 0 => rfl
  | j + 1 => (len_bindC (fun a => mapL (fun τ => a :: τ) (tupL P j)) (Nat.pow P.length j)
      (fun _ => (len_mapL2 _ _).trans (len_tupL P j)) P).trans (Nat.mul_comm _ _)

/-- code bounds: a pair of vectors, a tuple of pairs, the tuple list. -/
def cPr (M B : Nat) : Nat := cL M B + cL M B + 2 + cL M B
def cTu (M B T : Nat) : Nat := T * (2 * cPr M B + 2) + 2
def cTL (M B T K : Nat) : Nat := K * (2 * cTu M B T + 2) + 2

theorem code_pr (M B : Nat) (x y : List Nat) (hx : allB M x) (hxn : x.length <= B) (hy : allB M y) (hyn : y.length <= B) :
    (cV (vc (.prod (.list .nat) (.list .nat)) ((x, y) : Ty.D (.prod (.list .nat) (.list .nat))))).length <= cPr M B := by
  show (Found.Pnp4.enc (cV (vcL vcN x)) (cV (vcL vcN y))).length <= _
  rw [enc_len]
  have h1 := codeL M B x hx hxn
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h1) (Nat.le_refl 2)) (codeL M B y hy hyn)

theorem code_list (t : Ty) (E K : Nat) (l : List (Ty.D t)) (h : forall a, List.Mem a l -> (cV (vc t a)).length <= E)
    (hK : l.length <= K) : (cV (vc (.list t) l)).length <= K * (2 * E + 2) + 2 :=
  Nat.le_trans (Found.Pnp3090.vcL_le (vc t) E l h) (Nat.add_le_add_right (Nat.mul_le_mul_right _ hK) 2)

/-- every vector of the list has entries at most M and length at most B. -/
def Bd (M B : Nat) (X : List (List Nat)) : Prop := forall x, List.Mem x X -> allB M x /\ x.length <= B

theorem code_tu (M B T : Nat) (X : List (List Nat)) (hX : Bd M B X) (τ : List (List Nat × List Nat))
    (hτ : InAll (prodL X X) τ) (hT : τ.length <= T) :
    (cV (vc (.list (.prod (.list .nat) (.list .nat))) τ)).length <= cTu M B T :=
  code_list (.prod (.list .nat) (.list .nat)) (cPr M B) T τ (fun z hz => by
    have hm := mem_prodI X X z (hτ z hz)
    exact code_pr M B z.1 z.2 (hX _ hm.1).1 (hX _ hm.1).2 (hX _ hm.2).1 (hX _ hm.2).2) hT

theorem code_tupL (M B T K : Nat) (X : List (List Nat)) (hX : Bd M B X) (j : Nat) (hjT : j <= T)
    (hK : Nat.le (Nat.pow (X.length * X.length) j) K) :
    (cV (vc (.list (.list (.prod (.list .nat) (.list .nat)))) (tupL (prodL X X) j))).length <= cTL M B T K :=
  code_list (.list (.prod (.list .nat) (.list .nat))) (cTu M B T) K _ (fun τ hτ => by
    have hm := mem_tupI (prodL X X) j τ hτ
    exact code_tu M B T X hX τ hm.2 (Nat.le_trans (Nat.le_of_eq hm.1) hjT))
    (Nat.le_trans (Nat.le_of_eq ((len_tupL _ j).trans (congrArg (fun k => Nat.pow k j) (len_prodL X X)))) hK)

end Found.Pnp3204

#print axioms Found.Pnp3204.mem_appI
#print axioms Found.Pnp3204.mem_bindI
#print axioms Found.Pnp3204.mem_mapI
#print axioms Found.Pnp3204.mem_prodI
#print axioms Found.Pnp3204.mem_tupI
#print axioms Found.Pnp3204.len_mapL2
#print axioms Found.Pnp3204.len_bindC
#print axioms Found.Pnp3204.len_prodL
#print axioms Found.Pnp3204.len_tupL
#print axioms Found.Pnp3204.code_pr
#print axioms Found.Pnp3204.code_list
#print axioms Found.Pnp3204.code_tu
#print axioms Found.Pnp3204.code_tupL
