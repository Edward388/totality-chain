/-
  T330 piece 237. found/Pnp237 -- the tableau CNF is succinct and local (route W, step W1:
  local checkability of the concrete machine tableau, the starting property of the algorithmic
  method; PNP_MAP.md 'new candidate').

  The window clauses of Pnp9.windows are exactly the clauses scl delta k W t j b p for
  t < T, j < W, b < k and p in {0,1}^(3k): a clause is named by a short index that does not
  involve T, and it reads only times t, t + 1 and cells leftIdx W j, j, j + 1.
    * Mem: list membership; mem_app_l, mem_app_r, mem_app;
    * mem_forR, forR_mem: membership in Pnp9.forR;
    * mem_mapCl, mapCl_mem: membership in Pnp8.mapCl;
    * scl: the clause with a given index;
    * windows_succ, succ_windows: the two directions of the succinct description;
    * readV_loc, scl_local: every variable of scl t j b p is at time t (read) or at time t + 1,
      cell j, bit b (written), and the read cells are leftIdx W j, j and j + 1.
  This property does not relativize: an oracle machine's tableau reads the oracle tape at
  positions that are not neighbours. Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp9

namespace Found.Pnp237

open Found.Pnp8 (allBits InL wc mapCl window)
open Found.Pnp9 (V forR readV leftIdx nbV windows)

def Mem {β : Type} (c : β) : List β -> Prop
  | [] => False
  | d :: ds => c = d \/ Mem c ds

theorem mem_app_l {β : Type} (c : β) (B : List β) : forall A : List β, Mem c A -> Mem c (A ++ B)
  | [], h => False.elim h
  | _ :: A, h => Or.elim h (fun e => Or.inl e) (fun h' => Or.inr (mem_app_l c B A h'))

theorem mem_app_r {β : Type} (c : β) (B : List β) : forall A : List β, Mem c B -> Mem c (A ++ B)
  | [], h => h
  | _ :: A, h => Or.inr (mem_app_r c B A h)

theorem mem_app {β : Type} (c : β) (B : List β) : forall A : List β, Mem c (A ++ B) -> Mem c A \/ Mem c B
  | [], h => Or.inr h
  | _ :: A, h => Or.elim h (fun e => Or.inl (Or.inl e))
      (fun h' => Or.elim (mem_app c B A h') (fun a => Or.inl (Or.inr a)) (fun b => Or.inr b))

theorem mem_forR {β : Type} (c : β) (g : Nat -> List β) : forall n, Mem c (forR n g) ->
    Exists fun i => i < n /\ Mem c (g i)
  | 0, h => False.elim h
  | n + 1, h => Or.elim (mem_app c (g n) (forR n g) h)
      (fun a => match mem_forR c g n a with
        | Exists.intro i hi => Exists.intro i (And.intro (Nat.lt_succ_of_lt hi.1) hi.2))
      (fun b => Exists.intro n (And.intro (Nat.lt_succ_self n) b))

theorem forR_mem {β : Type} (c : β) (g : Nat -> List β) : forall n i, i < n -> Mem c (g i) -> Mem c (forR n g)
  | 0, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | n + 1, i, hi, h => by
    cases Found.Pnp9.lt_succ_cases i n hi with
    | inl hl => exact mem_app_l c (g n) (forR n g) (forR_mem c g n i hl h)
    | inr he => rw [he] at h; exact mem_app_r c (g n) (forR n g) h

section
variable {α : Type} (ys : List α) (x : α) (d : List Bool -> Bool)

theorem mem_mapCl (c : List (Bool × α)) : forall ps : List (List Bool), Mem c (mapCl ys x d ps) ->
    Exists fun p => InL p ps /\ c = wc ys p [(d p, x)]
  | [], h => False.elim h
  | p :: ps, h => Or.elim h (fun e => Exists.intro p (And.intro (Or.inl rfl) e))
      (fun h' => match mem_mapCl c ps h' with
        | Exists.intro q hq => Exists.intro q (And.intro (Or.inr hq.1) hq.2))

theorem mapCl_mem (p : List Bool) : forall ps : List (List Bool), InL p ps -> Mem (wc ys p [(d p, x)]) (mapCl ys x d ps)
  | [], h => False.elim h
  | q :: ps, h => Or.elim h (fun e => Or.inl (by rw [e]))
      (fun h' => Or.inr (mapCl_mem p ps h'))

end

/-- The window clause with index (t, j, b, p). -/
def scl (delta : List Bool -> Nat -> Bool) (k W t j b : Nat) (p : List Bool) : List (Bool × V) :=
  wc (nbV k W t j) p [(delta p b, (t + 1, (j, b)))]

theorem windows_succ (delta : List Bool -> Nat -> Bool) (k W T : Nat) (c : List (Bool × V))
    (h : Mem c (windows delta k W T)) :
    Exists fun t => Exists fun j => Exists fun b => Exists fun p =>
      t < T /\ j < W /\ b < k /\ InL p (allBits (k + (k + k))) /\ c = scl delta k W t j b p :=
  match mem_forR c _ T h with
  | Exists.intro t ht => match mem_forR c _ W ht.2 with
    | Exists.intro j hj => match mem_forR c _ k hj.2 with
      | Exists.intro b hb => match mem_mapCl _ _ _ c _ hb.2 with
        | Exists.intro p hp => Exists.intro t (Exists.intro j (Exists.intro b (Exists.intro p
            (And.intro ht.1 (And.intro hj.1 (And.intro hb.1 (And.intro hp.1 hp.2)))))))

theorem succ_windows (delta : List Bool -> Nat -> Bool) (k W T t j b : Nat) (p : List Bool)
    (ht : t < T) (hj : j < W) (hb : b < k) (hp : InL p (allBits (k + (k + k)))) :
    Mem (scl delta k W t j b p) (windows delta k W T) :=
  forR_mem _ _ T t ht (forR_mem _ _ W j hj (forR_mem _ _ k b hb
    (mapCl_mem (nbV k W t j) (t + 1, (j, b)) (fun q => delta q b) p _ hp)))

theorem readV_loc (t c : Nat) (v : V) : forall k b, Mem v (readV t c b k) -> v.1 = t /\ v.2.1 = c
  | 0, _, h => False.elim h
  | k + 1, b, h => Or.elim h (fun e => by rw [e]; exact And.intro rfl rfl) (fun h' => readV_loc t c v k (b + 1) h')

theorem wc_mem {α : Type} (l : Bool × α) (tl : List (Bool × α)) : forall (ys : List α) (p : List Bool),
    Mem l (wc ys p tl) -> Mem l.2 ys \/ Mem l tl
  | [], _, h => Or.inr h
  | _ :: _, [], h => Or.inr h
  | y :: ys, q :: p, h => Or.elim h (fun e => Or.inl (Or.inl (by rw [e])))
      (fun h' => Or.elim (wc_mem l tl ys p h') (fun a => Or.inl (Or.inr a)) (fun b => Or.inr b))

/-- Locality: a literal of scl reads cell leftIdx W j, j or j + 1 at time t, or is the
  written variable (t + 1, (j, b)). -/
theorem scl_local (delta : List Bool -> Nat -> Bool) (k W t j b : Nat) (p : List Bool) (l : Bool × V)
    (h : Mem l (scl delta k W t j b p)) :
    (l.2.1 = t /\ (l.2.2.1 = leftIdx W j \/ l.2.2.1 = j \/ l.2.2.1 = j + 1)) \/ l.2 = (t + 1, (j, b)) := by
  cases wc_mem l _ (nbV k W t j) p h with
  | inl hv =>
    refine Or.inl ?_
    cases mem_app l.2 _ _ hv with
    | inl a => have r := readV_loc t _ l.2 k 0 a; exact And.intro r.1 (Or.inl r.2)
    | inr a =>
      cases mem_app l.2 _ _ a with
      | inl a2 => have r := readV_loc t _ l.2 k 0 a2; exact And.intro r.1 (Or.inr (Or.inl r.2))
      | inr a3 => have r := readV_loc t _ l.2 k 0 a3; exact And.intro r.1 (Or.inr (Or.inr r.2))
  | inr ht =>
    refine Or.inr ?_
    cases ht with
    | inl e => rw [e]
    | inr f => exact False.elim f

end Found.Pnp237

#print axioms Found.Pnp237.mem_app
#print axioms Found.Pnp237.mem_forR
#print axioms Found.Pnp237.forR_mem
#print axioms Found.Pnp237.mem_mapCl
#print axioms Found.Pnp237.mapCl_mem
#print axioms Found.Pnp237.windows_succ
#print axioms Found.Pnp237.succ_windows
#print axioms Found.Pnp237.readV_loc
#print axioms Found.Pnp237.wc_mem
#print axioms Found.Pnp237.scl_local
#print axioms Found.Pnp237.mem_app_l
#print axioms Found.Pnp237.mem_app_r
