/-
  T330 piece 2317. found/Pnp2317 -- appending wires that read only earlier wires (cell 3, 5' step 3: ACC0 formulas
  as circuits, step 1).

  refB k g says that the formula g reads only the wires below k. Such a formula has the same value on any two value
  lists that agree below k (ev_ext). A list G of formulas that all read below |vs| (allR) adds, on top of the values
  vs, exactly the values of its formulas on vs (acc_flat): the new wires do not see each other. Read back, the wire
  |vs| + r of vs ++ L is the wire r of L (rdW_app_len), and the r-th entry of the values of a generated list genF f k
  is the value of f r (rdW_gen).
    * refB, refB_mono, ev_ext, allR, allR_mono, mapE, mapE_congr, acc_flat, rdW_app_len, genF, len_genF, rdW_snoc,
      rdW_gen, len_mapE.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp679
import found.Pnp2303
import found.Pnp2310
import found.Owf140
import found.Pnp650

namespace Found.Pnp2317

set_option autoImplicit false

open Found.Pnp314 (FmV evV)
open Found.Pnp679 (Circ rdW rdV accC)
open Found.Pnp2303 (and_true_iff)
open Found.Pnp2310 (ltb ltb_lt lt_ltb)
open Found.Owf140 (app_assoc' lenB_app)

def refB (k : Nat) : FmV (Sum Nat Nat) -> Bool
  | .var (.inl _) => true
  | .var (.inr w) => ltb w k
  | .cst _ => true
  | .neg f => refB k f
  | .and f g => refB k f && refB k g
  | .or f g => refB k f && refB k g

theorem refB_mono (k k' : Nat) (hk : k <= k') : forall g : FmV (Sum Nat Nat), refB k g = true -> refB k' g = true
  | .var (.inl _), _ => rfl
  | .var (.inr w), h => lt_ltb w k' (Nat.lt_of_lt_of_le (ltb_lt w k h) hk)
  | .cst _, _ => rfl
  | .neg f, h => refB_mono k k' hk f h
  | .and f g, h => by
    have ⟨h1, h2⟩ := (and_true_iff _ _).mp h
    exact (and_true_iff _ _).mpr (And.intro (refB_mono k k' hk f h1) (refB_mono k k' hk g h2))
  | .or f g, h => by
    have ⟨h1, h2⟩ := (and_true_iff _ _).mp h
    exact (and_true_iff _ _).mpr (And.intro (refB_mono k k' hk f h1) (refB_mono k k' hk g h2))

theorem ev_ext (x : Nat -> Bool) (vs vs' : List Bool) (k : Nat) (h : forall w, w < k -> rdW vs w = rdW vs' w) :
    forall g : FmV (Sum Nat Nat), refB k g = true -> evV (rdV x vs) g = evV (rdV x vs') g
  | .var (.inl _), _ => rfl
  | .var (.inr w), hg => h w (ltb_lt w k hg)
  | .cst _, _ => rfl
  | .neg f, hg => congrArg (fun b => !b) (ev_ext x vs vs' k h f hg)
  | .and f g, hg => by
    have ⟨h1, h2⟩ := (and_true_iff _ _).mp hg
    show (evV (rdV x vs) f && evV (rdV x vs) g) = (evV (rdV x vs') f && evV (rdV x vs') g)
    rw [ev_ext x vs vs' k h f h1, ev_ext x vs vs' k h g h2]
  | .or f g, hg => by
    have ⟨h1, h2⟩ := (and_true_iff _ _).mp hg
    show (evV (rdV x vs) f || evV (rdV x vs) g) = (evV (rdV x vs') f || evV (rdV x vs') g)
    rw [ev_ext x vs vs' k h f h1, ev_ext x vs vs' k h g h2]

def allR (k : Nat) : Circ -> Bool
  | [] => true
  | g :: G => refB k g && allR k G

theorem allR_mono (k k' : Nat) (hk : k <= k') : forall G : Circ, allR k G = true -> allR k' G = true
  | [], _ => rfl
  | g :: G, h => by
    have ⟨h1, h2⟩ := (and_true_iff _ _).mp h
    exact (and_true_iff _ _).mpr (And.intro (refB_mono k k' hk g h1) (allR_mono k k' hk G h2))

def mapE (e : FmV (Sum Nat Nat) -> Bool) : Circ -> List Bool
  | [] => []
  | g :: G => e g :: mapE e G

theorem len_mapE (e : FmV (Sum Nat Nat) -> Bool) : forall G : Circ, (mapE e G).length = G.length
  | [] => rfl
  | _ :: G => congrArg Nat.succ (len_mapE e G)

theorem mapE_congr (x : Nat -> Bool) (vs vs' : List Bool) (k : Nat) (h : forall w, w < k -> rdW vs w = rdW vs' w) :
    forall G : Circ, allR k G = true -> mapE (evV (rdV x vs)) G = mapE (evV (rdV x vs')) G
  | [], _ => rfl
  | g :: G, hG => by
    have ⟨h1, h2⟩ := (and_true_iff _ _).mp hG
    show evV (rdV x vs) g :: mapE (evV (rdV x vs)) G = evV (rdV x vs') g :: mapE (evV (rdV x vs')) G
    rw [ev_ext x vs vs' k h g h1, mapE_congr x vs vs' k h G h2]

theorem app_nil' : forall l : List Bool, l ++ [] = l
  | [] => rfl
  | b :: l => congrArg (List.cons b) (app_nil' l)

theorem nthW_app' : forall (vs ws : List Bool) (w : Nat), w < vs.length -> rdW (vs ++ ws) w = rdW vs w
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: vs, ws, w + 1, h => nthW_app' vs ws w (Nat.lt_of_succ_lt_succ h)

/-- Wires that read only below |vs| add their values on vs. -/
theorem acc_flat (x : Nat -> Bool) : forall (G : Circ) (vs : List Bool), allR vs.length G = true ->
    accC x vs G = vs ++ mapE (evV (rdV x vs)) G
  | [], vs, _ => by
    show vs = vs ++ []
    exact (app_nil' vs).symm
  | g :: G, vs, hG => by
    have ⟨_, h2⟩ := (and_true_iff _ _).mp hG
    have hl : (vs ++ [evV (rdV x vs) g]).length = vs.length + 1 := lenB_app vs _
    have h2' : allR (vs ++ [evV (rdV x vs) g]).length G = true := by
      rw [hl]; exact allR_mono vs.length (vs.length + 1) (Nat.le_succ _) G h2
    show accC x (vs ++ [evV (rdV x vs) g]) G = vs ++ (evV (rdV x vs) g :: mapE (evV (rdV x vs)) G)
    rw [acc_flat x G _ h2', mapE_congr x (vs ++ [evV (rdV x vs) g]) vs vs.length
      (fun w hw => nthW_app' vs _ w hw) G h2, app_assoc']
    rfl

theorem rdW_app_len : forall (vs L : List Bool) (r : Nat), rdW (vs ++ L) (vs.length + r) = rdW L r
  | [], L, r => by rw [show ([] : List Bool).length + r = r from Nat.zero_add r]; rfl
  | _ :: vs, L, r => by
    rw [show (List.length (_ :: vs)) + r = (vs.length + r) + 1 from Nat.succ_add vs.length r]
    exact rdW_app_len vs L r

/-- The list f 0, ..., f (k - 1). -/
def genF (f : Nat -> FmV (Sum Nat Nat)) : Nat -> Circ
  | 0 => []
  | k + 1 => genF f k ++ [f k]

theorem len_genF (f : Nat -> FmV (Sum Nat Nat)) : forall k : Nat, (genF f k).length = k
  | 0 => rfl
  | k + 1 => by
    show (genF f k ++ [f k]).length = k + 1
    rw [Found.Pnp650.len_app, len_genF f k]
    rfl

theorem mapE_app (e : FmV (Sum Nat Nat) -> Bool) : forall (A B : Circ), mapE e (A ++ B) = mapE e A ++ mapE e B
  | [], _ => rfl
  | g :: A, B => congrArg (List.cons (e g)) (mapE_app e A B)

theorem rdW_gen (e : FmV (Sum Nat Nat) -> Bool) (f : Nat -> FmV (Sum Nat Nat)) :
    forall (k r : Nat), r < k -> rdW (mapE e (genF f k)) r = e (f r)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, r, h => by
    show rdW (mapE e (genF f k ++ [f k])) r = e (f r)
    rw [mapE_app]
    cases Nat.lt_or_ge r k with
    | inl hl =>
      rw [nthW_app' _ _ r (by rw [len_mapE, len_genF]; exact hl)]
      exact rdW_gen e f k r hl
    | inr hg =>
      have e1 : r = k := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      subst e1
      have e2 := rdW_app_len (mapE e (genF f r)) (mapE e [f r]) 0
      rw [len_mapE, len_genF, Nat.add_zero] at e2
      rw [e2]
      rfl

end Found.Pnp2317
#print axioms Found.Pnp2317.app_nil'
#print axioms Found.Pnp2317.refB
#print axioms Found.Pnp2317.refB_mono
#print axioms Found.Pnp2317.ev_ext
#print axioms Found.Pnp2317.allR
#print axioms Found.Pnp2317.allR_mono
#print axioms Found.Pnp2317.mapE
#print axioms Found.Pnp2317.len_mapE
#print axioms Found.Pnp2317.mapE_congr
#print axioms Found.Pnp2317.nthW_app'
#print axioms Found.Pnp2317.acc_flat
#print axioms Found.Pnp2317.rdW_app_len
#print axioms Found.Pnp2317.genF
#print axioms Found.Pnp2317.len_genF
#print axioms Found.Pnp2317.mapE_app
#print axioms Found.Pnp2317.rdW_gen
