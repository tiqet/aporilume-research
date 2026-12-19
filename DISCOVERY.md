# Publication discovery layer

The public repository remains the source of the static Pages site. No external API or runtime service is required. The discovery generator uses the existing public catalog, canonical article JSON-LD, edition metadata and public manuscripts. It refuses missing editions, duplicate editions, mismatched catalog metadata, unpinned manuscript links, missing PDF paths and unexpected stale generated files. No private checkout is read.

## Every publication (Hermes)

1. Prepare the approved edition in a clean public checkout or staging export, preserving prior artifacts. Update the public catalog, version-specific HTML and public manuscript/PDF as usual. Stage **only intended** public files with `git add` so they are included in the root checksum inventory.
2. With Node.js 22+ already available (no npm dependencies), run `node tools/discovery.mjs --write`. If unavailable on the VPS, use an existing authorized build environment; do not install new tools without the applicable approval.
3. Stage the generated files and root `SHA256SUMS`; run `node tools/discovery.mjs --check` and `sha256sum --quiet -c SHA256SUMS`. Review the diff, exact edition links, review/provenance statements and unchanged historical source bytes. Include generated files and manifest in the same publication commit. Do not copy private files or rewrite earlier releases.
4. After the authorized deployment, GET the manifest, sitemap, Atom feed and new edition's JSON/Markdown from aporilume.com. Compare generated SHA-256 values with live bytes. Check canonical HTTP status and content type. HTTP success is not evidence of search indexing.

The GitHub workflow checks the committed layer on pull requests and main pushes without write permissions or credentials. Existing branch-based Pages deployment is independent of CI; the local pre-publication check is essential. For a strict deployment gate, configure a required PR check or a future custom Pages deployment after separate infrastructure review.

## Schema and limitations

Schema 1.0.0 is a deterministic static representation of public notes; no build-time timestamps. Manifest updated date is the latest published edition date, not the last deployment time. The note-level candidate summary comes from the current public catalog; historical editions use their own description, manuscript and status. Unknown verification, novelty, DOI and author fields remain null rather than fabricated. Public manuscripts are copied verbatim; SHA-256 is recorded. Confirm the manuscript matches its pinned release when preparing the publication. Sitemap omits noindex aliases. Atom is limited to 50 editions. IDs have at least five digits, with no upper width bound. Future withdrawn notes without a current edition require explicit schema policy. The root inventory includes the current Git tree; existing release manifests and assets are not modified. Keep the generator and workflow in future exports. If layout changes, update the generator deliberately and test before deployment.
