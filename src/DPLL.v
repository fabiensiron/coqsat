From Coq Require Import Lists.List Arith.Wf_nat.
From CoqSat Require Import Literal CNF Assignment Restrict.
Import ListNotations.

Inductive result := Sat (model : assignment) | Unsat.
Inductive action := Done | Conflict | Propagate (l : literal) | Branch (l : literal).

Fixpoint find_unit (f : cnf) : option literal :=
  match f with
  | [] => None
  | [l] :: _ => Some l
  | _ :: rest => find_unit rest
  end.

Definition empty_clause (c : clause) : bool :=
  match c with [] => true | _ => false end.

Definition choose (f : cnf) : action :=
  if existsb empty_clause f then Conflict
  else match find_unit f with
       | Some l => Propagate l
       | None =>
           match f with
           | [] => Done
           | [] :: _ => Conflict
           | (first :: _) :: _ => Branch first
           end
       end.

Lemma find_unit_sound f l : find_unit f = Some l -> In [l] f.
Proof.
  induction f as [| c rest IH]; [discriminate |].
  destruct c as [| k [| j tail]]; simpl.
  - intro H. right. now apply IH.
  - intro H. inversion H. now left.
  - intro H. right. now apply IH.
Qed.

Definition valid_action (f : cnf) (next : action) : Prop :=
  match next with
  | Done => f = []
  | Conflict => In [] f
  | Propagate l => In [l] f
  | Branch l => occurs (variable l) f
  end.

Lemma choose_sound f : valid_action f (choose f).
Proof.
  unfold choose. destruct (existsb empty_clause f) eqn:Hem.
  - apply existsb_exists in Hem as [c [Hin Hempty]].
    destruct c; [exact Hin | discriminate].
  - destruct (find_unit f) as [l |] eqn:Hunit.
    + now apply find_unit_sound.
    + destruct f as [| [| first tail] rest]; [reflexivity | now left |].
      exists (first :: tail), first. simpl. auto.
Qed.

Lemma unit_occurs f l : In [l] f -> occurs (variable l) f.
Proof. intro Hin. exists [l], l. simpl. auto. Qed.

Lemma complement_occurs f l :
  occurs (variable l) f -> occurs (variable (complement l)) f.
Proof. now rewrite variable_complement. Qed.

(* The recursive caller supplies [descend] for occurring variables only. *)
Definition search_step a f
    (descend : forall l, occurs (variable l) f -> result)
    (next : action) : valid_action f next -> result :=
  match next with
  | Done => fun _ => Sat a
  | Conflict => fun _ => Unsat
  | Propagate l => fun Hunit => descend l (unit_occurs f l Hunit)
  | Branch l => fun Hocc =>
      match descend l Hocc with
      | Sat model => Sat model
      | Unsat => descend (complement l) (complement_occurs f l Hocc)
      end
  end.

Definition smaller := ltof cnf literal_count.

Fixpoint search_acc (a : assignment) (f : cnf) (acc : Acc smaller f) {struct acc} : result :=
  match acc with
  | Acc_intro _ children =>
      search_step a f
        (fun l Hocc => search_acc (l :: a) (restrict f l)
                         (children _ (restrict_count_lt f l Hocc)))
        (choose f) (choose_sound f)
  end.

Definition search a f := search_acc a f (well_founded_ltof cnf literal_count f).
Definition solve (f : cnf) : result := search [] f.
