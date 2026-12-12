/-
  T330 piece 168. found/Pnp168 -- the node conditions of a whole derivation (proof complexity
  ladder, step 3: bounded-depth Frege).

  For a Tait derivation d, need d lists the formulas whose k-evaluation conditions are used at
  its nodes: the disjunction orL G of every line G, and the side formulas of the rules. If every
  formula of need d is good (E1, KC, KComp) and of depth <= D, E3 and E4 hold for all lists of
  depth <= D, every initial sequent is true and andL [] has the empty branch, then every node is
  Ok (ok_of). For the layer evaluation Tv D the tree of andL [] is the false leaf at every level
  (tree_andNil), so the empty branch condition holds (tv_andNil), and a derivation of the empty
  sequent whose needed formulas are good contradicts no_refutation (tv_no_refutation).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp167

namespace Found.Pnp168

open Found.Pnp116 (mem_app_l mem_app_r)
open Found.Pnp132 (Fm dual dualL depth TD)
open Found.Pnp134 (E1 KC KComp E3 E4 Tr LineOk Ok no_refutation)
open Found.Pnp136 (MT brs)
open Found.Pnp143 (InjR)
open Found.Pnp153 (PgU)
open Found.Pnp156 (extB)
open Found.Pnp161 (depth_dual tree Tv)
open Found.Pnp164 (tree_low e3_e4)

section
variable {Pg Hl : List Nat} {k : Nat} {T : Fm -> List (Nat × Nat) -> Prop} {H : List (List Fm)}

def Good (Pg Hl : List Nat) (k : Nat) (T : Fm -> List (Nat × Nat) -> Prop) (A : Fm) : Prop :=
  E1 Pg Hl k T A /\ KC Pg Hl k T A /\ KComp Pg Hl k T A

/-- The formulas whose conditions are used at the nodes of a derivation. -/
def need : {G : List Fm} -> TD H G -> List Fm
  | _, .hyp _ _ => []
  | _, .em G v _ _ => [Fm.orL G, Fm.lit v true]
  | _, .orI G l f _ p => Fm.orL (Fm.orL l :: G) :: Fm.orL (f :: G) :: Fm.orL l :: f :: need p
  | _, .andNil G => [Fm.orL (Fm.andL [] :: G)]
  | _, .andCons G f l p q => Fm.orL (Fm.andL (f :: l) :: G) :: Fm.orL (f :: G) :: Fm.orL (Fm.andL l :: G) ::
      f :: Fm.andL (f :: l) :: Fm.andL l :: (need p ++ need q)
  | _, .cut G f p q => Fm.orL G :: Fm.orL (f :: G) :: Fm.orL (dual f :: G) :: f :: (need p ++ need q)
  | _, .weak G G' _ p => Fm.orL G' :: Fm.orL G :: need p

theorem ok_of (D : Nat) (hE : forall L, depth (Fm.orL L) <= D -> E3 T L /\ E4 T L)
    (hH : forall G, G ∈ H -> Tr T G) (h0 : T (Fm.andL []) []) :
    forall (G : List Fm) (d : TD H G), (forall A, A ∈ need d -> Good Pg Hl k T A /\ depth A <= D) ->
    Ok Pg Hl k T d := by
  have lo : forall G : List Fm, Good Pg Hl k T (Fm.orL G) /\ depth (Fm.orL G) <= D -> LineOk Pg Hl k T G :=
    fun G h => And.intro h.1.2.1 (And.intro h.1.2.2 (hE G h.2))
  have tl : forall {x a : Fm} {l : List Fm}, x ∈ l -> x ∈ a :: l := fun h => List.Mem.tail _ h
  intro G d
  induction d with
  | hyp G h => exact fun _ => hH G h
  | em G v _ _ =>
    intro hN
    exact And.intro (lo G (hN _ (List.Mem.head _))) (hN _ (tl (List.Mem.head _))).1.2.2
  | orI G l f _ p ih =>
    intro hN
    have q3 := hN _ (tl (tl (List.Mem.head _)))
    exact And.intro (ih (fun A h => hN A (tl (tl (tl (tl h))))))
      (And.intro (lo _ (hN _ (List.Mem.head _)))
      (And.intro (lo _ (hN _ (tl (List.Mem.head _))))
      (And.intro q3.1.2.2 (And.intro (hE l q3.2).2 (hN _ (tl (tl (tl (List.Mem.head _))))).1.1))))
  | andNil G =>
    intro hN
    exact And.intro (lo _ (hN _ (List.Mem.head _))) h0
  | andCons G f l p q ihp ihq =>
    intro hN
    have qf := hN _ (tl (tl (tl (List.Mem.head _))))
    have qa := hN _ (tl (tl (tl (tl (List.Mem.head _)))))
    have ql := hN _ (tl (tl (tl (tl (tl (List.Mem.head _))))))
    have d1 : depth (Fm.orL (dualL l)) <= D := Nat.le_trans (Nat.le_of_eq (depth_dual (Fm.andL l))) ql.2
    have d2 : depth (Fm.orL (dual f :: dualL l)) <= D :=
      Nat.le_trans (Nat.le_of_eq (depth_dual (Fm.andL (f :: l)))) qa.2
    exact And.intro (ihp (fun A h => hN A (tl (tl (tl (tl (tl (tl (mem_app_l A (need q) (need p) h)))))))))
      (And.intro (ihq (fun A h => hN A (tl (tl (tl (tl (tl (tl (mem_app_r A (need q) (need p) h)))))))))
      (And.intro (lo _ (hN _ (List.Mem.head _)))
      (And.intro (lo _ (hN _ (tl (List.Mem.head _))))
      (And.intro (lo _ (hN _ (tl (tl (List.Mem.head _)))))
      (And.intro (hE (dualL l) d1).2
      (And.intro (hE (dual f :: dualL l) d2).1
      (And.intro qf.1.2.1
      (And.intro qa.1.2.2
      (And.intro qf.1.1 ql.1.1)))))))))
  | cut G f p q ihp ihq =>
    intro hN
    have qf := hN _ (tl (tl (tl (List.Mem.head _))))
    exact And.intro (ihp (fun A h => hN A (tl (tl (tl (tl (mem_app_l A (need q) (need p) h)))))))
      (And.intro (ihq (fun A h => hN A (tl (tl (tl (tl (mem_app_r A (need q) (need p) h)))))))
      (And.intro (lo _ (hN _ (List.Mem.head _)))
      (And.intro (lo _ (hN _ (tl (List.Mem.head _))))
      (And.intro (lo _ (hN _ (tl (tl (List.Mem.head _)))))
      (And.intro qf.1.2.1 qf.1.1)))))
  | weak G G' _ p ih =>
    intro hN
    exact And.intro (ih (fun A h => hN A (tl (tl h))))
      (And.intro (lo _ (hN _ (List.Mem.head _))) (lo _ (hN _ (tl (List.Mem.head _)))))

end

theorem tree_andNil (N : Nat) (rs : Nat -> Nat -> Nat) (dc : Nat -> Option (Nat × Nat)) :
    forall D : Nat, tree N rs dc D (Fm.andL []) = MT.leaf false
  | 0 => rfl
  | 1 => rfl
  | i + 2 => by
    have h : depth (Fm.andL []) <= i + 1 := Nat.succ_le_succ (Nat.zero_le i)
    rw [tree_low N rs dc (i + 1) _ h, tree_andNil N rs dc (i + 1)]
    rfl

theorem tv_andNil (N : Nat) (rs : Nat -> Nat -> Nat) (dc : Nat -> Option (Nat × Nat)) (D : Nat) :
    Tv N rs dc D (Fm.andL []) [] := by
  show ([], false) ∈ brs (tree N rs dc D (Fm.andL []))
  rw [tree_andNil N rs dc D]
  exact List.Mem.head _

theorem tv_no_refutation (N : Nat) (rs : Nat -> Nat -> Nat) (dc : Nat -> Option (Nat × Nat)) (D : Nat)
    (hinj : forall i, i <= D -> InjR N (rs i))
    (hext : forall i, i < D -> extB N (rs i) (rs (i + 1)) = true)
    (hdc : forall v i j, dc v = some (i, j) -> i ∈ PgU N (rs 0))
    (Pg Hl : List Nat) (k : Nat) (H : List (List Fm)) (hk : k + k + k + k <= Hl.length)
    (hH : forall G, G ∈ H -> Tr (Tv N rs dc D) G) (d : TD H [])
    (hN : forall A, A ∈ need d -> Good Pg Hl k (Tv N rs dc D) A /\ depth A <= D) : False :=
  no_refutation hk d
    (ok_of D (fun L hL => e3_e4 N rs dc D hinj hext hdc L hL) hH (tv_andNil N rs dc D) [] d hN)
    (tv_andNil N rs dc D)

end Found.Pnp168

#print axioms Found.Pnp168.ok_of
#print axioms Found.Pnp168.tree_andNil
#print axioms Found.Pnp168.tv_andNil
#print axioms Found.Pnp168.tv_no_refutation
