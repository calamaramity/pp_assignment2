// Please, before you do anything else, add your names here:
// Group:    <Group number>
// Member 1: <Full name 1>: <Student number 1>
// Member 2: <Full name 2>: <Student number 2>

include "assignment.dfy"
 
module Submission refines Assignment {
  // reverses the first k+1 elements of a
  method Flip(a: array<int>, k: int) 
    modifies a
    requires 0 <= k < a.Length
    ensures multiset(a[..]) == multiset(old(a[..]))
  {
    var mid := k / 2 as int;

    for i := 0 to mid
      invariant 0 <= k < a.Length
      invariant
    {
      a[i], a[k-i] := a[k-i], a[i];
    }
    //assert forall i :: 0 <= i <= mid ==> a[i] == old(a[k-i]);
  }

  // Index of a maximum of a[0..size).
  method IndexOfMax(a: array<int>, size: int) returns (m: int) 
    requires 0 < size <= a.Length
    ensures 0 <= m < size
    ensures forall i :: 0 <= i < size ==> a[i] <= a[m]
  {
    m := 0;
    for i := 0 to size
      invariant 0 <= m < size
      invariant forall j :: 0 <= j < i <= size ==> a[j] <= a[m]
    {
      if a[i] >= a[m] {
        m := i;
      }
    }
    assert forall i :: 0 <= i < size ==> a[i] <= a[m];
  }
  
  @TimeLimit(60)
  // TODO: add invariants, etc.
  method PancakeSort(a: array<int>)
    // postconditions copied from module Assignment
    ensures sorted(a, 0, a.Length)
    ensures multiset(a[..]) == multiset(old(a[..]))
  {
    var size := a.Length;

    while size > 1 
      invariant 0 <= size <= a.Length
      invariant size < a.Length ==> forall p :: 0 <= p < size ==> a[p] <= a[size]
      invariant forall p,q :: 0 <= p < size <= q < a.Length ==> a[p] <= a[q]
    {
      var m := IndexOfMax(a, size);
      //assert forall p :: 0 <= p < size ==> a[m] >= a[p];
      Flip(a, m);  
      //a[0], a[m] := a[m], a[0];                   
      //assert forall p :: 0 <= p < size ==> a[0] >= a[p];
      Flip(a, size - 1);
      //a[0], a[size - 1] := a[size - 1], a[0];
      //assert forall p :: 0 <= p < size ==> a[size - 1] >= a[p];          
      size := size - 1;
    }
    assert sorted(a, 0, a.Length);
  } 
}
