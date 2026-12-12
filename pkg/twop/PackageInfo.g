SetPackageInfo(rec(
 PackageName := "TwoP",
 Subtitle := "Explicit theoretical construction of transitive groups of degree 2p",
 Version := "0.2.0",
 Date := "08/11/2026",
 Status := "dev",
 Persons := [],
 License := "GPL-2.0-or-later",
 # Reserved unpublished metadata URLs; no public hosting/archive is claimed.
 PackageWWWHome := "https://twop.invalid/",
 PackageInfoURL := "https://twop.invalid/PackageInfo.g",
 README_URL := "https://twop.invalid/PACKAGE_README.txt",
 ArchiveURL := "https://twop.invalid/twop",
 ArchiveFormats := "",
 AbstractHTML := "Construct actual permutation groups of degree twice a prime from the theoretical classification. Includes independent tests and separate Hulpke and ParGAP comparisons.",
 PackageDoc := [],
 Dependencies := rec(
  GAP := ">= 4.16",
  NeededOtherPackages := [],
  SuggestedOtherPackages := [["primgrp", ">= 4.0"], ["digraphs", ">= 1.15"],
   ["json", ">= 2.4"], ["io", ">= 4.8"]],
  ExternalConditions := []),
 AvailabilityTest := ReturnTrue,
 Autoload := false
));
