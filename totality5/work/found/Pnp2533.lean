/-
  T330 piece 2533. found/Pnp2533 -- chain 6-7, RedPP step 4: circuit satisfiability with a fixed input pattern, as a
  Sigma_3 instance that is a projection of x.
  A pattern p gives, for every input position i < N, either nothing (a free witness bit) or a template bit s
  (a constant, or the input bit x_j), and the instance asks for an assignment u that follows the pattern on positions
  below N with circuit output 1. The template CNF tmplK C o p N is KC C o (Pnp2531) with constant polarities plus a
  unit clause on (0, i) of polarity s for every fixed position. Filling the template with x gives KC C o plus the
  filled unit clauses (fill_tmpl); a filled assignment satisfies the units exactly when it follows the pattern
  (units_iff), so the filled CNF is satisfiable exactly when the pattern instance is (kp_sat). Shifting the tags by 2
  (Sig3Bin.shiftF) makes it a Sigma_3 instance whose binary encoding is the fixed template hdr W ++ tCnfB W (...)
  filled with x (encK_fill): every encoding bit is a constant or a bit of x. With well-formedness WF W at that width,
  sg of the encoding is the pattern instance (sg_kp).
    * unitsT, tmplK, unitsF, Follows, map_app', fill_units, fill_tmpl, cl_one, units_iff, kp_sat, tmplKS, encK_fill,
      sg_kp.
  CIC dependence: none.
-/
import found.Pnp2531
import found.Pnp2525
namespace Found.Pnp2533
set_option autoImplicit false
open LibAccCoEdCnf (Lit litT clT cnfT)
open LibAccBinCnf (TLit fillB fillLit fill cst cLit tCnfB fill_cnf map_map map_id' map_congr' fill_cst)
open LibAccSig3Bin (shiftF encSig3 hdr WF Sig3Lang Sig3True sat_sig3 enc_inj fill_app shT)
open Found.Pnp679 (Circ rdW evalC)
open Found.Pnp2531 (KC kc_sound kc_comp)
open Found.Pnp2527 (cnfT_app band_t)

/-- Unit clauses of the pattern below N, with template polarities. -/
def unitsT (p : Nat -> Option (Sum Bool Nat)) : Nat -> List (List TLit)
  | 0 => []
  | i + 1 =>
    match p i with
    | none => unitsT p i
    | some s => [(s, (0, i))] :: unitsT p i

/-- The template CNF of a pattern instance. -/
def tmplK (C : Circ) (o : Nat) (p : Nat -> Option (Sum Bool Nat)) (N : Nat) : List (List TLit) :=
  LibAccMcsp.mapB (LibAccMcsp.mapB cLit) (KC C o) ++ unitsT p N

/-- The filled unit clauses. -/
def unitsF (x : Nat -> Bool) (p : Nat -> Option (Sum Bool Nat)) : Nat -> List (List Lit)
  | 0 => []
  | i + 1 =>
    match p i with
    | none => unitsF x p i
    | some s => [(fillB x s, (0, i))] :: unitsF x p i

/-- u follows the pattern below N, read with x. -/
def Follows (x : Nat -> Bool) (p : Nat -> Option (Sum Bool Nat)) (N : Nat) (u : Nat -> Bool) : Prop :=
  forall i, i < N -> forall s, p i = some s -> u i = fillB x s

theorem map_app' {A B : Type} (f : A -> B) : forall a b : List A,
    LibAccMcsp.mapB f (a ++ b) = LibAccMcsp.mapB f a ++ LibAccMcsp.mapB f b
  | [], _ => rfl
  | x :: a, b => congrArg (f x :: ·) (map_app' f a b)

theorem fill_units (x : Nat -> Bool) (p : Nat -> Option (Sum Bool Nat)) : forall N : Nat,
    LibAccMcsp.mapB (LibAccMcsp.mapB (fillLit x)) (unitsT p N) = unitsF x p N
  | 0 => rfl
  | i + 1 => by
    show LibAccMcsp.mapB (LibAccMcsp.mapB (fillLit x))
        (match p i with | none => unitsT p i | some s => [(s, (0, i))] :: unitsT p i) =
      (match p i with | none => unitsF x p i | some s => [(fillB x s, (0, i))] :: unitsF x p i)
    cases p i with
    | none => exact fill_units x p i
    | some s =>
      show [(fillB x s, (0, i))] :: LibAccMcsp.mapB (LibAccMcsp.mapB (fillLit x)) (unitsT p i) = _
      rw [fill_units x p i]

/-- **Filling the template gives KC C o plus the filled unit clauses.** -/
theorem fill_tmpl (x : Nat -> Bool) (C : Circ) (o : Nat) (p : Nat -> Option (Sum Bool Nat)) (N : Nat) :
    LibAccMcsp.mapB (LibAccMcsp.mapB (fillLit x)) (tmplK C o p N) = KC C o ++ unitsF x p N := by
  rw [tmplK, map_app', map_map, fill_units]
  have e1 : LibAccMcsp.mapB (fun c => LibAccMcsp.mapB (fillLit x) (LibAccMcsp.mapB cLit c)) (KC C o) = KC C o :=
    map_id' _ (fun c => by rw [map_map]; exact map_id' _ (fun _ => rfl) c) _
  rw [e1]

theorem cl_one (a : Prod Nat Nat -> Bool) (b : Bool) (v : Prod Nat Nat) : clT a [(b, v)] = true <-> a v = b := by
  cases b with
  | true =>
    show (a v || false) = true <-> a v = true
    cases a v with
    | true => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | false => exact ⟨fun h => h, fun h => h⟩
  | false =>
    show ((!a v) || false) = true <-> a v = false
    cases a v with
    | true => exact ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
    | false => exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- **The filled unit clauses hold exactly when the tag-0 values follow the pattern.** -/
theorem units_iff (x : Nat -> Bool) (p : Nat -> Option (Sum Bool Nat)) (a : Prod Nat Nat -> Bool) : forall N : Nat,
    cnfT a (unitsF x p N) = true <-> Follows x p N (fun i => a (0, i))
  | 0 => ⟨fun _ _ hi => absurd hi (Nat.not_succ_le_zero _), fun _ => rfl⟩
  | i + 1 => by
    have ih := units_iff x p a i
    have step : cnfT a (unitsF x p (i + 1)) = true <->
        ((forall s, p i = some s -> a (0, i) = fillB x s) /\ cnfT a (unitsF x p i) = true) := by
      show cnfT a (match p i with | none => unitsF x p i | some s => [(fillB x s, (0, i))] :: unitsF x p i) = true <-> _
      cases hp : p i with
      | none => exact ⟨fun h => ⟨fun _ e => (by cases e), h⟩, fun h => h.2⟩
      | some s =>
        show (clT a [(fillB x s, (0, i))] && cnfT a (unitsF x p i)) = true <-> _
        constructor
        · intro h
          have hb := band_t _ _ h
          exact ⟨fun s' e => by
            have es : s = s' := Option.some.inj e
            rw [← es]; exact (cl_one a _ _).1 hb.1, hb.2⟩
        · intro h
          rw [(cl_one a _ _).2 (h.1 s rfl), h.2]; rfl
    refine step.trans ⟨fun h j hj => ?_, fun h => ⟨fun s e => h i (Nat.lt_succ_self i) s e, ih.2 (fun j hj => h j (Nat.lt_succ_of_lt hj))⟩⟩
    cases Nat.lt_or_ge j i with
    | inl hl => exact ih.1 h.2 j hl
    | inr hg =>
      have e : j = i := Nat.le_antisymm (Nat.le_of_lt_succ hj) hg
      rw [e]; exact h.1

/-- **The filled CNF is satisfiable exactly when some assignment following the pattern makes the circuit output 1.** -/
theorem kp_sat (x : Nat -> Bool) (C : Circ) (o : Nat) (ho : o < C.length) (p : Nat -> Option (Sum Bool Nat)) (N : Nat) :
    (Exists fun a : Prod Nat Nat -> Bool => cnfT a (KC C o ++ unitsF x p N) = true) <->
    Exists fun u : Nat -> Bool => Follows x p N u /\ rdW (evalC u C) o = true := by
  constructor
  · intro ⟨a, h⟩
    have hb := band_t _ _ ((cnfT_app a _ _).symm.trans h)
    exact ⟨fun i => a (0, i), (units_iff x p a N).1 hb.2, kc_sound a C o ho hb.1⟩
  · intro ⟨u, hf, hc⟩
    have ⟨b, hb0, hb⟩ := kc_comp u C o ho hc
    refine ⟨b, ?_⟩
    have hu : cnfT b (unitsF x p N) = true :=
      (units_iff x p b N).2 (fun i hi s e => (hb0 i).trans (hf i hi s e))
    rw [cnfT_app, hb, hu]; rfl

/-- The template with tags shifted by 2. -/
def tmplKS (C : Circ) (o : Nat) (p : Nat -> Option (Sum Bool Nat)) (N : Nat) : List (List TLit) :=
  LibAccMcsp.mapB (LibAccMcsp.mapB shT) (tmplK C o p N)

/-- **Projection**: the Sigma_3 encoding of the shifted filled CNF is a fixed template filled with x. -/
theorem encK_fill (x : Nat -> Bool) (C : Circ) (o : Nat) (p : Nat -> Option (Sum Bool Nat)) (N W : Nat) :
    encSig3 W (shiftF (KC C o ++ unitsF x p N)) = fill x (cst (hdr W) ++ tCnfB W (tmplKS C o p N)) := by
  rw [fill_app, fill_cst, fill_cnf]
  have e : LibAccMcsp.mapB (LibAccMcsp.mapB (fillLit x)) (tmplKS C o p N) = shiftF (KC C o ++ unitsF x p N) := by
    rw [shiftF, ← fill_tmpl x C o p N, tmplKS, map_map, map_map]
    exact map_congr' _ _ (fun c => by rw [map_map, map_map]; exact map_congr' _ _ (fun _ => rfl) c) _
  rw [e]; rfl

/-- **sg of the encoding is the pattern instance** (given well-formedness at width W). -/
theorem sg_kp (x : Nat -> Bool) (C : Circ) (o : Nat) (ho : o < C.length) (p : Nat -> Option (Sum Bool Nat)) (N W : Nat)
    (hw : WF W (shiftF (KC C o ++ unitsF x p N))) :
    Found.Pnp2525.sg (encSig3 W (shiftF (KC C o ++ unitsF x p N))) = true <->
    Exists fun u : Nat -> Bool => Follows x p N u /\ rdW (evalC u C) o = true := by
  refine (Found.Pnp2456.bridge _).trans ?_
  refine Iff.trans ?_ (kp_sat x C o ho p N)
  constructor
  · intro ⟨W', f, hw', e, ht⟩
    have q := enc_inj W W' _ f hw hw' e
    rw [← q.2] at ht
    exact (sat_sig3 _).1 ht
  · intro hs
    exact ⟨W, _, hw, rfl, (sat_sig3 _).2 hs⟩

end Found.Pnp2533

#print axioms Found.Pnp2533.map_app'
#print axioms Found.Pnp2533.fill_units
#print axioms Found.Pnp2533.fill_tmpl
#print axioms Found.Pnp2533.cl_one
#print axioms Found.Pnp2533.units_iff
#print axioms Found.Pnp2533.kp_sat
#print axioms Found.Pnp2533.encK_fill
#print axioms Found.Pnp2533.sg_kp
