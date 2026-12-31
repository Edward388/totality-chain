/-
  T330 piece 3312. found/Pnp3312 -- H67 route (i), MagU piece U3c-6a: seed bits that cut back into a chosen seed family.
  seedsA A w a R s [] (Pnp3285) cuts R blocks of A = a w bits off s and each block into a words of length w, and the
  round loop reads round m's seed as selS of that list. For a family g with a words of length w in each g m, the bits
  encSd g R = blk (g (R-1)) ++ ... ++ blk (g 0), where blk ws writes the words of ws last to first (wordsB (revL ws)),
  are cut back exactly: chunkA reads a block back as cList ws (chunk_words, fold_rev, cApp_nil), seedsA reads the bits
  back as the list of cList (g 0), ..., cList (g (R-1)) (seeds_enc), so round m selects cList (g m) (sel_enc). The
  bits have length R (a w) (len_encSd).
    * wordsB, encSd, cApp, foldE, listUp, app_nil', allW_rev (AllW of Pnp1653, allW_app of Pnp1674, len_app of Pnp464,
      appG_assoc of Pnp2996), len_revL,
      len_words, chunk_words, foldE_app, fold_rev, cApp_nil, seeds_enc, len_listUp, sel_last, sel_up, sel_enc,
      len_encSd.
  CIC dependence: none.
-/
import found.Pnp3285
import found.Pnp3160
import found.Owf331
import found.Pnp1674
import found.Pnp464
import found.Pnp2996
namespace Found.Pnp3312
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Owf37 (tk dp)
open Found.Pnp614 (cList)
open Found.Pnp3108 (revL)
open Found.Pnp3283 (chunkA)
open Found.Pnp3285 (seedsA)
open Found.Pnp3160 (selS)
open Found.Pnp1653 (AllW)
open Found.Pnp1674 (allW_app)
open Found.Pnp464 (len_app)
open Found.Pnp2996 (appG_assoc)

def wordsB : List (List Bool) -> List Bool
  | [] => []
  | v :: vs => v ++ wordsB vs

/-- the bits of a seed family: the block of g R first. -/
def encSd (g : Nat -> List (List Bool)) : Nat -> List Bool
  | 0 => []
  | R + 1 => wordsB (revL (g R)) ++ encSd g R

def cApp : List (List Bool) -> List Bool -> List Bool
  | [], acc => acc
  | x :: l, acc => enc x (cApp l acc)

def foldE : List (List Bool) -> List Bool -> List Bool
  | [], acc => acc
  | v :: vs, acc => foldE vs (enc v acc)

def listUp (g : Nat -> List (List Bool)) : Nat -> List (List Bool)
  | 0 => []
  | R + 1 => listUp g R ++ [cList (fun x => x) (g R)]

theorem app_nil' {A : Type} : forall x : List A, x ++ [] = x
  | [] => rfl
  | a :: x => congrArg (a :: ·) (app_nil' x)

theorem allW_rev (w : Nat) : forall x : List (List Bool), AllW w x -> AllW w (revL x)
  | [], _ => trivial
  | v :: x, h => allW_app w (revL x) [v] (allW_rev w x h.2) ⟨h.1, trivial⟩

theorem len_revL {A : Type} : forall x : List A, (revL x).length = x.length
  | [] => rfl
  | _ :: x => (len_app (revL x) _).trans (congrArg Nat.succ (len_revL x))

theorem len_words (w : Nat) : forall vs : List (List Bool), AllW w vs -> (wordsB vs).length = vs.length * w
  | [], _ => (Nat.zero_mul w).symm
  | v :: vs, h => by
    show (v ++ wordsB vs).length = (vs.length + 1) * w
    rw [len_app, len_words w vs h.2, h.1, Nat.succ_mul, Nat.add_comm]

/-- a block is read back word by word. -/
theorem chunk_words (w : Nat) : forall (vs : List (List Bool)) (rest acc : List Bool), AllW w vs ->
    chunkA w vs.length (wordsB vs ++ rest) acc = foldE vs acc
  | [], _, _, _ => rfl
  | v :: vs, rest, acc, h => by
    show chunkA w vs.length (dp w ((v ++ wordsB vs) ++ rest)) (enc (tk w ((v ++ wordsB vs) ++ rest)) acc) = foldE vs (enc v acc)
    rw [appG_assoc v (wordsB vs) rest]
    have e1 := Found.Owf331.tk_app_exact v (wordsB vs ++ rest)
    have e2 := Found.Owf331.dp_app_exact v (wordsB vs ++ rest)
    rw [h.1] at e1 e2
    rw [e1, e2]
    exact chunk_words w vs rest (enc v acc) h.2

theorem foldE_app : forall (x y : List (List Bool)) (acc : List Bool), foldE (x ++ y) acc = foldE y (foldE x acc)
  | [], _, _ => rfl
  | v :: x, y, acc => foldE_app x y (enc v acc)

theorem fold_rev : forall (ws : List (List Bool)) (acc : List Bool), foldE (revL ws) acc = cApp ws acc
  | [], _ => rfl
  | x :: ws, acc => (foldE_app (revL ws) [x] acc).trans (congrArg (enc x) (fold_rev ws acc))

theorem cApp_nil : forall ws : List (List Bool), cApp ws [] = cList (fun x => x) ws
  | [] => rfl
  | x :: ws => congrArg (enc x) (cApp_nil ws)

/-- **the seed bits are cut back into the family.** -/
theorem seeds_enc (A w a : Nat) (g : Nat -> List (List Bool)) (hA : A = a * w) : forall (R : Nat) (rest : List Bool)
    (acc : List (List Bool)), (forall m, m < R -> (g m).length = a /\ AllW w (g m)) ->
    seedsA A w a R (encSd g R ++ rest) acc = listUp g R ++ acc
  | 0, _, _, _ => rfl
  | R + 1, rest, acc, hg => by
    have hR := hg R (Nat.lt_succ_self R)
    have hw : AllW w (revL (g R)) := allW_rev w (g R) hR.2
    have hl : (wordsB (revL (g R))).length = A := by
      rw [len_words w (revL (g R)) hw, len_revL, hR.1, hA]
    show seedsA A w a R (dp A ((wordsB (revL (g R)) ++ encSd g R) ++ rest))
      (chunkA w a (tk A ((wordsB (revL (g R)) ++ encSd g R) ++ rest)) [] :: acc) = (listUp g R ++ [cList (fun x => x) (g R)]) ++ acc
    rw [appG_assoc (wordsB (revL (g R))) (encSd g R) rest]
    have e1 := Found.Owf331.tk_app_exact (wordsB (revL (g R))) (encSd g R ++ rest)
    have e2 := Found.Owf331.dp_app_exact (wordsB (revL (g R))) (encSd g R ++ rest)
    rw [hl] at e1 e2
    rw [e1, e2]
    have hc : chunkA w a (wordsB (revL (g R))) [] = cList (fun x => x) (g R) := by
      have e3 := chunk_words w (revL (g R)) [] [] hw
      rw [app_nil', len_revL, hR.1] at e3
      rw [e3, fold_rev, cApp_nil]
    rw [hc, seeds_enc A w a g hA R rest _ (fun m hm => hg m (Nat.lt_succ_of_lt hm)), appG_assoc]
    rfl

theorem len_listUp (g : Nat -> List (List Bool)) : forall R : Nat, (listUp g R).length = R
  | 0 => rfl
  | R + 1 => (len_app (listUp g R) _).trans (congrArg Nat.succ (len_listUp g R))

theorem sel_last : forall (l acc : List (List Bool)) (x : List Bool), selS (l ++ x :: acc) l.length = x
  | [], _, _ => rfl
  | _ :: l, acc, x => sel_last l acc x

theorem sel_up (g : Nat -> List (List Bool)) : forall (R : Nat) (acc : List (List Bool)) (m : Nat), m < R ->
    selS (listUp g R ++ acc) m = cList (fun x => x) (g m)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | R + 1, acc, m, h => by
    show selS ((listUp g R ++ [cList (fun x => x) (g R)]) ++ acc) m = _
    rw [appG_assoc]
    cases Nat.lt_or_ge m R with
    | inl hm => exact sel_up g R _ m hm
    | inr hm =>
      have e : m = R := Nat.le_antisymm (Nat.le_of_lt_succ h) hm
      subst e
      have e2 := sel_last (listUp g m) acc (cList (fun x => x) (g m))
      rw [len_listUp] at e2
      exact e2

/-- **round m of the loop selects the code of g m.** -/
theorem sel_enc (A w a R : Nat) (g : Nat -> List (List Bool)) (hA : A = a * w)
    (hg : forall m, m < R -> (g m).length = a /\ AllW w (g m)) (m : Nat) (hm : m < R) :
    selS (seedsA A w a R (encSd g R) []) m = cList (fun x => x) (g m) := by
  have e := seeds_enc A w a g hA R [] [] hg
  rw [app_nil', app_nil'] at e
  rw [e]
  have e2 := sel_up g R [] m hm
  rw [app_nil'] at e2
  exact e2

theorem len_encSd (A w a : Nat) (g : Nat -> List (List Bool)) (hA : A = a * w) : forall R : Nat,
    (forall m, m < R -> (g m).length = a /\ AllW w (g m)) -> (encSd g R).length = R * A
  | 0, _ => (Nat.zero_mul A).symm
  | R + 1, hg => by
    have hR := hg R (Nat.lt_succ_self R)
    show (wordsB (revL (g R)) ++ encSd g R).length = (R + 1) * A
    rw [len_app, len_words w (revL (g R)) (allW_rev w (g R) hR.2), len_revL, hR.1, <- hA,
      len_encSd A w a g hA R (fun m hm => hg m (Nat.lt_succ_of_lt hm)), Nat.succ_mul, Nat.add_comm]

end Found.Pnp3312

#print axioms Found.Pnp3312.app_nil'
#print axioms Found.Pnp3312.allW_rev
#print axioms Found.Pnp3312.len_revL
#print axioms Found.Pnp3312.len_words
#print axioms Found.Pnp3312.chunk_words
#print axioms Found.Pnp3312.foldE_app
#print axioms Found.Pnp3312.fold_rev
#print axioms Found.Pnp3312.cApp_nil
#print axioms Found.Pnp3312.seeds_enc
#print axioms Found.Pnp3312.len_listUp
#print axioms Found.Pnp3312.sel_last
#print axioms Found.Pnp3312.sel_up
#print axioms Found.Pnp3312.sel_enc
#print axioms Found.Pnp3312.len_encSd
