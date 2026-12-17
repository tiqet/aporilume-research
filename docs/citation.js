const panel = document.querySelector('.note-cite');
if (panel && navigator.clipboard?.writeText) {
  const button = panel.querySelector('button');
  const citation = panel.querySelector('.citation-text');
  const status = panel.querySelector('[role=status]');
  button.hidden = false;
  button.addEventListener('click', async () => {
    status.textContent = '';
    try {
      await navigator.clipboard.writeText(citation.textContent.trim());
      status.textContent = 'Citation copied.';
    } catch {
      citation.focus();
      const range = document.createRange();
      range.selectNodeContents(citation);
      const selection = window.getSelection();
      selection.removeAllRanges();
      selection.addRange(range);
      status.textContent = 'Use your device’s Copy command.';
    }
  });
  panel.addEventListener('toggle', () => { status.textContent = ''; });
}
