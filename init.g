if LoadPackage("primgrp")<>true then Error("PrimGrp is required"); fi;
if IsExistingFile("pq_transitive_groups/gap/product_action.g") then
  PQWorkspaceDirectory := DirectoryCurrent();;
  Read("pq_transitive_groups/gap/product_action.g");;
  Read("pq_transitive_groups/gap/affine.g");;
  Read("pq_transitive_groups/gap/simple.g");;
  Read("pq_transitive_groups/gap/affine_conjugacy.g");;
  Read("pq_transitive_groups/gap/conjugacy.g");;
  Read("pq_transitive_groups/gap/constructor.g");;
else
  PQWorkspaceDirectory := Directory(Filename(DirectoryCurrent(), ".."));;
  Read("gap/product_action.g");;
  Read("gap/affine.g");;
  Read("gap/simple.g");;
  Read("gap/affine_conjugacy.g");;
  Read("gap/conjugacy.g");;
  Read("gap/constructor.g");;
fi;
